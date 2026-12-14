#!/usr/bin/env python3
"""Audit the WoodallQuarter Lean 4 source and replay closed proof terms in independent kernels."""

from __future__ import annotations

import argparse
import ast
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "WoodallQuarter"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?:\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b|set_option\s+linter\.)"
)
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
KERNEL_REPORTS = {
    "leanchecker": ROOT / "leanchecker_report.txt",
    "leanchecker-paranoid": ROOT / "leanchecker_paranoid_report.txt",
}
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

HEADLINES = [
    "woodall_quarter_bound",
    "woodall_tau_ge_9_three_dijoins",
    "woodall_tau_ge_2_two_dijoins",
    "rooted_tree_marginal_and_coloring",
    "edmonds_branching_theorem",
    "extremal_five_shores_theorem",
]
ORIGINAL = tuple(HEADLINES)
DELTA = [
    "minimum_separated_five_shores",
    "eight_packing_separated",
    "eight_packing_same_tail",
    "fractional_prescribed_root",
    "fractional_all_roots",
    "complete_bipartite_limit",
    "complete_bipartite_sharp",
    "plane_duality_three_orders",
    "planar_map_duality",
    "height_two_reduction",
    "source_regularization",
    "tight_dicut_gluing",
    "abstract_repeat_partition",
    "one_color_hall",
    "free_repeat_stars",
    "simultaneous_multigraph",
    "minimal_normalized_failure",
    "repeat_test_equivalence",
    "path_exchange",
    "eriksson_fractional_separator",
    "eriksson_all_source_sets",
]
HEADLINES.extend(DELTA)
SUPPORT = [
    "Strict.separate",
    "Strict.remainder",
    "Strict.strict_budget",
    "Strict.strict_charge",
    "Strict.strict_tree",
    "Strict.strict_fractional",
    "strict_extremal",
    "Coexistence.qualifies",
    "Coincident.same_tail",
    "Coincident.no_strict",
    "Coincident.family",
    "Bipartite.integer_limit",
    "Bipartite.perfect",
    "Bipartite.sharp",
    "Bipartite.upper",
    "RingGraph.acyclic",
    "RingGraph.full",
    "RingGraph.minimum",
    "RingGraph.terminal",
    "RingGraph.connected",
    "RingGraph.no_five",
    "RingGraph.projected",
    "RingGraph.available",
    "RingGraph.simultaneous",
    "Plane.telescope",
    "Plane.tension",
    "Plane.circulation",
    "Plane.circuit_cut",
    "Plane.cut_live",
    "Plane.girth",
    "Plane.feedback",
    "Plane.three_orders",
    "Plane.spans_map",
    "Plane.from_rotation",
    "Plane.minimal_iff",
    "Normalize.height_wide",
    "Normalize.height_project",
    "Normalize.cycles",
    "Normalize.degrees",
    "Normalize.regular_wide",
    "Normalize.regular_project",
    "Normalize.normalize",
    "Normalize.wide_quotient",
    "Normalize.quotient_stars",
    "Normalize.bipartite_stars",
    "Normalize.smallest",
    "Incidence.necessary",
    "Incidence.packing_repeat_iff",
    "Incidence.exchange",
    "Normalize.internal_side",
    "Normalize.smaller",
    "Normalize.glue",
    "Incidence.cut_count",
    "Incidence.hall",
    "Incidence.factor_hits",
    "Incidence.individual",
    "Incidence.regular_three",
    "Incidence.free_stars",
    "Incidence.two_ends",
    "Incidence.residual_iff",
    "Incidence.realization_iff",
    "Incidence.realized_packing",
    "Partition.whole_common",
    "Partition.whole_profile",
    "Partition.class_integral",
    "Partition.split_base",
    "Incidence.supermodular",
    "Incidence.normalized_bound",
    "Incidence.abstract_partition",
    "Eriksson.outward",
    "Eriksson.inward",
    "Eriksson.local_test",
    "Eriksson.all_tests",
    "Eriksson.all_cuts",
    "Eriksson.number_of_shores",
    "Eriksson.singleton_minimizers",
    "Eriksson.all_ideals",
    "Eriksson.tight_count",
    "Eriksson.only_stars",
    "Eriksson.sees",
    "Eriksson.exact_three",
    "Eriksson.five_arcs",
    "Eriksson.six_le_five",
    "Eriksson.no_shares",
    "Eriksson.no_prescribed",
    "packing_iff",
    "packing_le_cut",
    "eligible_full_packing",
    "fractional_limit",
    "source_strong",
    "source_iff_paths",
    "minimum_exists",
    "quarter_dijoins",
    "Separation.alternative",
    "uncross",
    "count_marks",
    "charge",
    "tree_estimate",
    "Dual.real_tree_estimate",
    "Dual.duality_uncrossing",
    "fractional",
    "cycle_approximation",
    "boundary_rounding",
    "reserve_coloring",
    "edmonds",
    "rooted_pairing",
    "mixed_two_cut",
    "reduce_failure",
    "two_colors",
    "quarter",
    "extremal",
]
MAIN_TARGETS = (
    [f"{PACKAGE}.{n}" for n in HEADLINES]
    + [f"{AUDIT}.spec_gate_{n}" for n in HEADLINES]
    + [f"{PACKAGE}.{n}" for n in SUPPORT]
    + [AUDIT + ".verified_bundle"]
)
# Freeze the full unqualified mathematical right-hand sides, including quantifier order.
SPEC_SHA = {
    "woodall_quarter_bound": "d0a081fd91661fda5849ae3652caee2cf08018cd8e1a04fa326f8fd3b8da312d",
    "woodall_tau_ge_9_three_dijoins": "109ad91ed2625e2d0d3a611d443b9490f271ed29d643bd89a4fd02efff7c6442",
    "woodall_tau_ge_2_two_dijoins": "78717a1409e4afe2d3e345cf324833772b6546b051f71d8c84117fff45994f95",
    "rooted_tree_marginal_and_coloring": "95ae579d181e230efcb10239e0c4c5b98c8817545050f9a7b78bdbceb736a590",
    "edmonds_branching_theorem": "30b91e9ea8362882231071da0fecf6587a75ae08587101e623a6f213ebf7f76b",
    "extremal_five_shores_theorem": "776e81c9df3c47f9eeb42f9b01df7d1c86d60961d86df604baaa9e64f65c47ad",
    "minimum_separated_five_shores": "a7922077e0f0d2eee8fdfb28e41faa95ca4ccc18de85c02fe7241d3261b03c90",
    "eight_packing_separated": "7f6b6a325f358a7d384c554251e12f574347541ea30227f7f7e1a21a8a795ba2",
    "eight_packing_same_tail": "32224efc834d3576eaffc63d91850d0695c6232af388d7b44f5c613c99a76d59",
    "fractional_prescribed_root": "8c1e6b6bbf5f23fb8c767dcf915bf727ba7d471cda02274244ee39f93215d84d",
    "fractional_all_roots": "e0d1a4dc38c4600dbaf71ddccb46dcf194d65bcdc731923124441440fc10e634",
    "complete_bipartite_limit": "a96c3ca778187a88f0a115022b2f054609a6b92d66117057c846655bd8a4101c",
    "complete_bipartite_sharp": "d9b05a927d8bef2e0d562b3642bfa79af8da3c09a6990144f2829c2e2f9ac408",
    "plane_duality_three_orders": "7915d451303f4d602207107b819d887c676e5e40aefb2eedf46effbaab540721",
    "planar_map_duality": "fea48b8a37a62a8e8b0e257ace4ca2df5d61150e1f0ddf110e8a9f4a11f53c6d",
    "height_two_reduction": "765ea42b155da9c1fa6c92ccbae467252cf06815dae16902c89418392a485eb1",
    "source_regularization": "824a8cd7368c2c327cfb0fff1b10c7c4d99da47746f6101cfff3620aca145dd3",
    "tight_dicut_gluing": "3330c3cbdcf18c3da550504a71f4654bdb6b550f9666832e9d4c153cc7086b39",
    "abstract_repeat_partition": "c78fc49bbf49f6dcc47dcb0d5b6e031edc5c71179ac7d373baf56b545b967f93",
    "one_color_hall": "403eafabce0b8cccb4ce2766e674cb90f92553ebe225400fe0580a2622a8ed3f",
    "free_repeat_stars": "8a307241a90b88feec42194c2096461ae4ec36514249a43e33ce79ef85e6c817",
    "simultaneous_multigraph": "68a8e5a45821c519c9916487b28aec8c1ec2873b2b6caefc51d92863e0bbc08d",
    "minimal_normalized_failure": "b0bb8724f948ab23495d7feda4141e9848cd23f50bba1a278e195cd556a15532",
    "repeat_test_equivalence": "c95ccc78b0ed4039d3173faa528793f5cc02adbb25a342332f694b4d15ddcfad",
    "path_exchange": "8f063bafa336433f86427b3f36031816661da48b53b2156fe21c0af2f96de256",
    "eriksson_fractional_separator": "20307d30f1d02f2d739d586261099cdf40532cbda716cf1e80b6f3d04b1fc98a",
    "eriksson_all_source_sets": "0454020e5df4e7ae915ad3628afa2f7fbe278ad8ebf9de365a952d4395906b33",
}

BASELINE = {
    "WoodallQuarter.lean": "d53483a66e6e92c0d4388dd18e15d2d9c7a3d435f1237670a56e2065537ae9ee",
    "WoodallQuarter/Audit.lean": "7dddbb9689c83c9a27c95ec131411984011ec6fc6d9dea61e7fcab1ed39f6e76",
    "WoodallQuarter/Charging.lean": "4403034be0f989883c67c6a90f8d52a6e3c64ca5dfb298117fd02f7cbbb097f1",
    "WoodallQuarter/Coexistence.lean": "a1891b00d7d856cf391901d9f5f259f7c206a0befda45df38f0ac15d01babae5",
    "WoodallQuarter/Components.lean": "eea77f660b03f87213281b7d9c011ff2842df6d1bfea30a94dbbdd0b165178f7",
    "WoodallQuarter/CycleApproximation.lean": "5c95bad34e473af504c678b7debb153957996cb0e5cf2ea0d6d9946d0b31f3ff",
    "WoodallQuarter/CycleRounding.lean": "3783da8ef654af472a833dffaaaffb34c4e7ae51c45ec42124d9369de465ac4b",
    "WoodallQuarter/DigraphCore.lean": "877aa1455ef0d4e68add70a17e4c6f8331255c87d529011cc6f34c5a60fa2d5a",
    "WoodallQuarter/DualCertificate.lean": "5287a426c2b534474c22e2717836c9de19df19ab5552fa65f35651ea4bccd070",
    "WoodallQuarter/DualityUncrossing.lean": "60386683d8b487ffdca27974ac2cb11fde149aa43807209c8c97ba83ee4d9cc1",
    "WoodallQuarter/EdmondsBranching.lean": "e91a6356187e45292ae6ea99a1be4a021604af6d72fb30ba2a97804d9ddf08ac",
    "WoodallQuarter/Flows.lean": "3762f3d7331f36f5b5e2ba2c2c5f7661d203eb4aef73d8a4f55235febdb50dc9",
    "WoodallQuarter/Fractional.lean": "94eb84f9f5fd8ac10190f58ad7f8cc744278e397f31653da76d439fbba6af80d",
    "WoodallQuarter/FractionalLimit.lean": "65f8d4fc346e1ee5bcd3205bfb56179a14e199767415327825e377966c8de02c",
    "WoodallQuarter/LayeredExample.lean": "66dfb3e7808704a817f8905a9d109866a77852eff7ba5bdf41cd09c72d16e3e1",
    "WoodallQuarter/Main.lean": "5d54f57db277d97741978993cd9400d28ce75a83c51930483a904360cc21f620",
    "WoodallQuarter/MainProofs.lean": "2871a37db16c2aedff59f33e677d86cfc7a2ad592af9509262da9d57f325917c",
    "WoodallQuarter/MarkCounting.lean": "4a007d6bd56a62b417397d65d488a718f9836de2cbdc92409764786b9be890c4",
    "WoodallQuarter/MixedCut.lean": "dee634a1a8388772da30c68072e2e6157c40357a1e69ea7c9aeb664a697007be",
    "WoodallQuarter/RealDuality.lean": "072a8ee83ac25186c479a5f15af0051a2a21e95f9aaede4f729541f49fd7fea7",
    "WoodallQuarter/RealTree.lean": "ea53fb0018a007f738068d4d40daa36d4f3c26afe931c2579cbb570229df3ea0",
    "WoodallQuarter/Reduction.lean": "896faa440ff5af39c8c83fce0a220d841bad0a142249a74600667640db80d98b",
    "WoodallQuarter/RootedPairing.lean": "914314680ca5be52a319db423224e2c60a97574f03453968ffd9e48a828794a4",
    "WoodallQuarter/SpecGates.lean": "8e54f931b48cd91540d53fb5b801d5003fa0776df47196327482435f57fb0d7a",
    "WoodallQuarter/StrongOrientation.lean": "c38107281dab782bfaad82db0948db8592070e35581c07c94ee8186f1152c5f1",
    "WoodallQuarter/TreeCharging.lean": "22ce637cf1eba39427cf260d70d68505903c87ab766f4e6929c27e651e65c973",
    "WoodallQuarter/TreeWeights.lean": "9ba9d374e89264b1992fce409398ea79f162a1fbcffe6be558a5a7de38b775dc"
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def check_eriksson_tables(package):
    """Cross-check the actual Lean witness arrays independently using integers."""
    src = (package / "ErikssonData.lean").read_text(encoding="utf-8")

    def table(name, rows, width=None):
        match = re.search(r"^def " + name + r" : [^\n]*?:=\s*(!\[.*?\])(?=\n(?:\n|def |--|theorem ))",
                          src, re.M | re.S)
        require(match, f"Missing witness array {name}")
        data = ast.literal_eval(match[1].replace("!", ""))
        require(len(data) == rows and (width is None or all(len(r) == width for r in data)),
                f"Wrong witness array dimensions for {name}")
        return data

    suppliers = table("suppliers", 24, 3)
    colors = table("colors", 24, 3)
    actual = table("actual", 18)
    pick = table("pick", 6, 24)
    require(all(sorted(c) == [0, 1, 2] for c in colors), "Non-rainbow sink")
    entries = sorted((s, t, colors[t][j]) for t, row in enumerate(suppliers)
                     for j, s in enumerate(row))
    require(Counter(s for s, _, _ in entries) == Counter({s: 4 for s in range(18)}),
            "Source degrees differ")
    manuscript = ROOT / "_refs" / "main.tex"
    if manuscript.is_file():
        rows = re.findall(r"(\d+)\s*&\s*\$([\d,]+)\$\s*&\s*\\texttt\{([012]{4})\}",
                          manuscript.read_text(encoding="utf-8"))
        published = [(int(s), int(t), int(c)) for s, ts, cs in rows
                     for t, c in zip(ts.split(","), cs)]
        require(len(rows) == 18 and published == entries, "Manuscript incidence or color mismatch")

    prescribed = [s // 6 for s in range(18)]
    parents = [(table(d + "Step", 6, 18), table(d + "Rank", 6, 18)) for d in ("out", "in")]
    for k, row in enumerate(pick):
        require(all(j in range(3) for j in row), "Invalid factor index")
        assignment = [suppliers[t][j] for t, j in enumerate(row)]
        target = prescribed if k < 3 else actual
        require(Counter(assignment) == Counter({s: 1 + (target[s] == k % 3) for s in range(18)}),
                f"Wrong repeat degrees for factor {k}")
        if k >= 3:
            require(all(colors[t][j] == k % 3 for t, j in enumerate(row)), "Wrong color witness")
        for inward, (step, rank) in enumerate(parents):
            for s in range(1, 18):
                t, j = step[k][s]
                require(t in range(24) and j in range(3), "Invalid parent edge")
                a, b = suppliers[t][j], assignment[t]
                if inward:
                    a, b = b, a
                require(a == s and rank[k][b] < rank[k][s], f"Invalid rank step at {k}, {s}")

    # Subset zeta transform counts all internal sinks, with multiplicities.
    size = 1 << 18
    inside = [0] * size
    pop = [bin(x).count("1") for x in range(size)]
    for row in suppliers:
        inside[sum(1 << s for s in set(row))] += 1
    for k in range(18):
        stride = 1 << k
        for start in range(stride, size, 2 * stride):
            for x in range(start, start + stride):
                inside[x] += inside[x - stride]
    masks = [sum(1 << s for s in range(18) if part[s] == i)
             for part in (prescribed, actual) for i in range(3)]
    require(all(pop[m] == 6 for m in masks), "Repeat class size differs")
    for x in range(1, size - 1):
        cost = 4 * pop[x] - 3 * inside[x]
        if cost < 4 or (cost == 4) != (pop[x] == 1):
            raise ValueError(f"Wrong minimum at source mask {x}")
        if pop[x] <= inside[x] and any(pop[x] + pop[x & m] <= inside[x] for m in masks):
            raise ValueError(f"Repeat condition failed at source mask {x}")
    print(f"Independent Lean table check passed for 72 incidences, 204 rank steps, "
          f"{size-2} proper nonempty source sets and both repeat partitions.")


def source_audit(require_complete=False):
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings = {}, {}, []
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        code = "\n".join(line.split("--", 1)[0] for line in lines)
        for match in FORBIDDEN.finditer(code):
            number = code.count("\n", 0, match.start()) + 1
            findings.append(f"{name}:{number}: {lines[number-1].strip()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = PRINT.findall(audit_text)
    require(Counter(explicit) == Counter(MAIN_TARGETS),
            f"Audit targets differ: {set(explicit) ^ set(MAIN_TARGETS)}")
    rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    require(f'rev = "{rev}"' in config and f'name = "{PACKAGE}"' in config, "Package or revision mismatch")
    manifest = ROOT / "lake-manifest.json"
    require(sha256(manifest) == "2d3ee2fccfad378b3904e24a8e0a9fd10880c779da47ced7d5a50b379aacaf31", "Reference manifest differs")
    package = ROOT / PACKAGE
    for path in files:
        body = path.read_text(encoding="utf-8")
        header = re.match(r"module\n\n(?:public import [\w.]+\n)+\n@\[expose\] public section\n", body)
        require(header, f"Wrong module header in {path}")
        require(not re.search(r"^\s*(?:(?:public|private|meta|all)\s+)*import\b",
                              body[header.end():], re.M), f"Import outside the header in {path}")
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): p for p in files}
    visited = set()
    def visit(name, ancestors):
        require(name in modules, f"Unresolved import {name}")
        require(name not in ancestors, f"Cycle of imports through {name}")
        if name in visited:
            return
        body = modules[name].read_text(encoding="utf-8")
        for mod in re.findall(r"^public import (\S+)$", body, re.MULTILINE):
            if mod != "Mathlib":
                visit(mod, ancestors | {name})
        visited.add(name)
    visit(PACKAGE, set())
    require(visited == set(modules), f"Unreachable source modules: {set(modules)-visited}")
    specs = (package / "SpecGates.lean").read_text(encoding="utf-8")
    delta_specs = (package / "SpecGate.lean").read_text(encoding="utf-8")
    main = (package / "Main.lean").read_text(encoding="utf-8")
    require(re.findall(r"^public import (\S+)$", modules[PACKAGE].read_text(), re.M) == [AUDIT],
            "Root must import just the audit")
    require(re.findall(r"^public import (\S+)$", specs, re.M) == ["Mathlib"],
            "Native specifications should import only Mathlib")
    require(re.findall(r"^public import (\S+)$", delta_specs, re.M) == ["Mathlib"],
            "New native specifications should import only Mathlib")
    require(re.findall(r"^public import (\S+)$", audit_text, re.M) == [PACKAGE + ".Main"],
            "Audit must import Main")
    require(set(re.findall(r"^theorem spec_gate_(\w+) :", audit_text, re.M)) == set(HEADLINES),
            "Unexpected gate set")
    require(audit_text.count(") := rfl") == len(HEADLINES), "Wrong number of definitional gates")
    for key in ("autoImplicit", "relaxedAutoImplicit"):
        require(re.search(r"^" + key + r"\s*=\s*false\s*$", config, re.M), f"Missing {key} = false")
    require('name = "woodall_quarter"' in config, "Unexpected Lake package name")
    data = json.loads(manifest.read_text())
    mathlib = [p for p in data["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == rev, "Manifest revision mismatch")
    def normalize(src):
        return " ".join(src.split())
    for name in HEADLINES:
        require(f"theorem {name} : SpecGate.{name} :=" in main, f"Missing headline {name}")
        spec = re.search(r"^def " + name + r" : Prop :=\s*(.+?)(?=\n\n(?:def |end ))",
                         specs if name in ORIGINAL else delta_specs, re.M | re.S)
        gate = re.search(r"^theorem spec_gate_" + name + r" :\s*SpecGate\." + name +
                         r"\s*=\s*\((.+?)\) := rfl$", audit_text, re.M | re.S)
        require(spec and gate, f"Missing native statement or rfl gate for {name}")
        rhs = normalize(gate[1])
        require(normalize(spec[1]) == rhs, f"Statement/gate mismatch for {name}")
        require(PACKAGE not in rhs and "SpecGate" not in rhs, f"Non-native RHS for {name}")
        require(hashlib.sha256(rhs.encode()).hexdigest() == SPEC_SHA[name],
                f"Native statement changed for {name}")
        require("SpecGate." + name in audit_text.split("theorem verified_bundle :", 1)[1],
                f"Missing bundle entry {name}")
    if require_complete:
        check_eriksson_tables(package)
        require(len(set(HEADLINES)) == len(HEADLINES) and set(HEADLINES) == set(SPEC_SHA),
                "Gate names and frozen mathematical statements differ")
        for text, names in ((specs, ORIGINAL), (delta_specs, DELTA)):
            require(re.findall(r"^def (\w+) : Prop :=", text, re.M) == list(names),
                    "Missing, reordered or unaudited specification")
        bundle = audit_text.split("theorem verified_bundle :", 1)[1].split("end WoodallQuarter.Audit", 1)[0]
        expected = " ∧ ".join("SpecGate." + n for n in HEADLINES)
        witness = "⟨" + ", ".join(PACKAGE + "." + n for n in HEADLINES) + "⟩"
        require(normalize(bundle) == expected + " := " + witness, "Bundle statement or witnesses differ")
        for filename, fingerprint in BASELINE.items():
            body = (ROOT / filename).read_text(encoding="utf-8")
            if filename == PACKAGE + "/Main.lean":
                body = re.sub(r"^public import WoodallQuarter\.(?:SpecGate|Coincident|CompleteBipartite|FaceWalks|TightContractions|Exchange|BasePartition|FreeStars|ErikssonLP)\n", "", body, flags=re.M)
                body = body.split("theorem " + DELTA[0] + " :", 1)[0] + "end WoodallQuarter\n"
            elif filename == PACKAGE + "/Audit.lean":
                # Reconstruct only the original bundle and printed targets for the baseline digest.
                prefix = body.split("theorem spec_gate_" + DELTA[0] + " :", 1)[0]
                old_bundle = "theorem verified_bundle :\n    " + " ∧\n    ".join("SpecGate." + n for n in ORIGINAL)
                old_bundle += " :=\n  ⟨" + ",\n    ".join(PACKAGE + "." + n for n in ORIGINAL) + "⟩\n\n"
                suffix = "end WoodallQuarter.Audit" + body.split("end WoodallQuarter.Audit", 1)[1]
                suffix = suffix.split("#print axioms WoodallQuarter." + DELTA[0], 1)[0]
                body = prefix + old_bundle + suffix + "#print axioms WoodallQuarter.Audit.verified_bundle\n"
            require(hashlib.sha256(body.encode()).hexdigest() == fingerprint, f"Changed baseline: {filename}")
        print(f"Complete source inventory passed. {len(BASELINE)} baseline files checked, "
              f"{len(DELTA)} additional gates and all bundle witnesses present.")
    all_code = "\n".join(p.read_text(encoding="utf-8") for p in files)
    for name in SUPPORT:
        require(re.search(r"^theorem " + re.escape(name.split(".")[-1]) + r"\b", all_code, re.M),
                f"Missing supporting theorem {name}")
    return {
        "static_targets": len(explicit),
        "reachable_modules": sorted(visited),
        "native_gates": HEADLINES,
        "manifest_sha256": sha256(manifest),
        "mathlib_revision": rev,
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in MAIN_TARGETS:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Run only static source hygiene checks.")
    parser.add_argument("--require-complete", action="store_true",
                        help="Also enforce the full source inventory, original proofs and exact bundle witnesses.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit(args.require_complete)
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    print(f"All {len(report['reachable_modules'])} modules reachable, imports acyclic. "
          f"{len(HEADLINES)} native rfl gate source comparisons passed.")
    if args.static_only:
        print(f"Forbidden constructs: {report['forbidden_constructs']}. Lean v{VERSION}, "
              f"Mathlib {report['mathlib_revision'][:8]}, manifest and {report['static_targets']} print targets checked.")
        print("Source checks only. Elaboration, warnings, proof dependencies and kernel replay are untested.")
        return

    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    with tempfile.TemporaryDirectory(prefix="woodall-audit-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).",
            flush=True,
        )
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
            replay_data = report[binary + "_from_export"]
            KERNEL_REPORTS[binary].write_text(
                f"{PACKAGE} {binary} --from-export\n"
                f"Lean v{VERSION}\nExport SHA-256: {report['export']['sha256']}\n"
                f"Exit code: {replay_data['exit_code']}\nSeconds: {replay_data['seconds']}\n"
                f"{replay_data['output']}\n", encoding="utf-8")
        if args.fresh:
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"{PACKAGE} Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"=============================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

    report["elapsed_seconds"] = elapsed(started)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    main()
