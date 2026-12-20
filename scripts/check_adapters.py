#!/usr/bin/env python3
"""Check adapter dependency boundaries and build the pinned portable consumers."""
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import tarfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CORE = ROOT / "packages/numerical-adapters"
FLOATLIB = ROOT / "packages/floatlib-adapter"
FLOATLIB_TESTS = (FLOATLIB / "BindingsTests.lean", FLOATLIB / "SupplierTests.lean",
                  FLOATLIB / "ReportedTests.lean")
EXAMPLES = ROOT / "examples/adapters/portable"
EXTERNAL = ("Mathlib.", "Batteries.", "Lean.", "Std.")
PORTABLE = {
    "rich": ["RichProof"],
    "horner": ["HornerProof"],
    "affine": ["AffineProof"],
    "triangular": ["TriangularProof", "TriangularDomain"],
}
# Every general regression belongs to both pins. Keep the two FP suppliers explicit.
FP_ONLY = {"NumericalAdapters.FPBackend", "NumericalAdapters.FPBindings"}
FP_TESTS = {"FPBackendTests", "FPBindingTests"}
TEST_ROOT = ROOT / "NumericalAdapters"
CORE_TESTS = sorted(".".join(p.relative_to(TEST_ROOT).with_suffix("").parts)
                    for p in TEST_ROOT.rglob("*Tests.lean")
                    if p.parent != TEST_ROOT or p.stem not in FP_TESTS)
ABSTRACT = EXAMPLES / "triangular/abstract"
GRID = {"fp": EXAMPLES / "grid/lean433", "floatlib": EXAMPLES / "grid/lean434"}
IMPORT = re.compile(r"^(?:(?:public|private)\s+)?import\s+(.+)$", re.M)

def declaration(path):
    return tomllib.loads(path.read_text())

def imports(path):
    return [name for line in IMPORT.findall(path.read_text())
            for name in line.split("--", 1)[0].split()]

def source(module):
    if module == "FloatLibNumericalAdapter" or module.startswith("FloatLibNumericalAdapter."):
        return FLOATLIB / (module.replace(".", "/") + ".lean")
    return ROOT / (module.replace(".", "/") + ".lean")

def closure(entry, allowed_external):
    visited = set()
    todo = [entry]
    while todo:
        module = todo.pop()
        if module in visited:
            continue
        visited.add(module)
        if module.startswith(allowed_external):
            continue
        path = source(module)
        if not path.is_file():
            raise ValueError(f"Missing project source: {module} ({path})")
        todo.extend(imports(path))
    return visited

def check_dependencies(modules, allowed, prefixes, label):
    bad = sorted(m for m in modules if m not in allowed and not m.startswith(EXTERNAL + prefixes))
    if bad:
        raise ValueError(f"{label} imports undeclared modules: {bad}")

def proof_policy(path):
    # Ignore comments, including nested Lean block comments, before looking for
    # proof escapes. This is a source policy check; Lean's axiom guards are the
    # actual dependency check performed by the builds below.
    text = path.read_text()
    clean = []
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            clean.append(text[i])
            i += 1
    code = "".join(clean)
    if re.search(r"\b(sorry|admit|native_decide)\b", code) or re.search(
            r"^\s*(?:(?:private|public|protected)\s+)*axiom\s", code, re.M):
        raise ValueError(f"Forbidden proof placeholder/axiom/oracle in {path}")

def shared_source(project, module, path):
    config = declaration(project / "lakefile.toml")
    library = next(x for x in config["lean_lib"] if x["name"] == module)
    if (project / library.get("srcDir", ".") / (module + ".lean")).resolve() != path.resolve():
        raise ValueError(f"{project} does not use the shared source {module}")
    if (project / (module + ".lean")).exists():
        raise ValueError(f"Duplicated shared source in {project}: {module}")

def check_pin(project, side):
    expected = "leanprover/lean4:v4.33.1" if side == "fp" else "leanprover/lean4:v4.34.0"
    if (project / "lean-toolchain").read_text().strip() != expected:
        raise ValueError(f"Unexpected consumer toolchain: {project}")

def boundaries():
    core = declaration(CORE / "lakefile.toml")
    if {r["name"] for r in core["require"]} != {"mathlib"}:
        raise ValueError("Core must depend only on mathlib")
    modules = closure("NumericalAdapterCore", EXTERNAL)
    owned = set(core["lean_lib"][0]["roots"])
    local = {m for m in modules if not m.startswith(EXTERNAL)}
    sources = {"NumericalAdapterCore", "NumericalAdapters"} | {
        ".".join(p.relative_to(ROOT).with_suffix("").parts)
        for p in (ROOT / "NumericalAdapters").rglob("*.lean")
        if not p.stem.endswith("Tests")
    }
    expected = sources - FP_ONLY
    if owned != expected - {"NumericalAdapters"}:
        raise ValueError("Core roots must exclude the shared NumericalAdapters prefix")
    for label, actual in [("globs", set(core["lean_lib"][0]["globs"])),
                          ("imports", local)]:
        if actual != expected:
            raise ValueError(f"Neutral {label} differ from sources: {sorted(actual ^ expected)}")
    if (CORE / core["lean_lib"][0]["srcDir"]).resolve() != ROOT:
        raise ValueError("Core must use the canonical repository sources")
    for module in sorted(expected):
        proof_policy(source(module))
    verification = imports(ROOT / "FP/Verification.lean")
    public = closure("FP", ("Init.",) + EXTERNAL)
    for module in ("FP.Adapters.Version", "FP.Adapters.Evaluation",
                   "FP.IEEE.Software.BasicText", "FP.IEEE.Software.ExceptionAudit"):
        test = module + "Tests"
        if module not in public or test not in verification:
            raise ValueError(f"Missing binary binding API or regression: {module}")
        if "#guard_msgs" not in source(test).read_text():
            raise ValueError(f"Missing binding axiom guards: {test}")
    for module in public | set(verification):
        if module == "FP" or module.startswith("FP."):
            proof_policy(source(module))
    if any(m.endswith("Tests") or m == "FP.Verification" for m in public):
        raise ValueError("Regression module in the public FP import graph")
    for module in CORE_TESTS:
        full = "NumericalAdapters." + module
        if full not in verification:
            raise ValueError(f"Missing core regression import in FP.Verification: {full}")
        dependencies = closure(full, EXTERNAL)
        check_dependencies(dependencies, expected | {full}, (), full)
        proof_policy(source(full))
        if "#print axioms" not in source(full).read_text():
            raise ValueError(f"Missing axiom guards: {full}")
    fp = declaration(ROOT / "lakefile.toml")
    legacy = next(lib for lib in fp["lean_lib"] if lib["name"] == "NumericalAdapters")
    if legacy.get("roots") != [] or expected & set(legacy["globs"]):
        raise ValueError("FP and core claim overlapping neutral modules")
    backend = declaration(FLOATLIB / "lakefile.toml")
    if {r["name"] for r in backend["require"]} != {"mathlib", "numerical-adapters", "floatlib"}:
        raise ValueError("Unexpected FloatLib adapter dependency")
    fl_modules = closure("FloatLibNumericalAdapter", ("FloatLib.",) + EXTERNAL)
    check_dependencies(fl_modules, expected | {"FloatLibNumericalAdapter"},
                       ("FloatLib.", "FloatLibNumericalAdapter."), "FloatLib adapter")
    fp_modules = closure("FPAdapter", EXTERNAL)
    check_dependencies(fp_modules, expected | {"FPAdapter"}, ("FP.",), "FP adapter")
    if fp_modules & FP_ONLY:
        raise ValueError("FPAdapter must use FP.Adapters supplier paths for standalone Lean imports")
    for name in ("ModeProfile", "RichIEEE", "ReportedIEEE", "EventLog", "Arithmetic",
                 "SelectedBinary", "SelectedDivision", "SelectedFMA", "SelectedCast",
                 "SelectedSum", "SelectedDot", "SelectedHorner", "SelectedMixed",
                 "SelectedEnclosure", "SelectedSafety", "SelectedEquivalence", "IEEEFaithful"):
        module = "FP.Adapters." + name
        test = module + "Tests"
        if module not in fp_modules or test not in verification:
            raise ValueError(f"Missing release API or regression import for {module}")
        proof_policy(source(module))
        proof_policy(source(test))
        if "#guard_msgs" not in source(test).read_text():
            raise ValueError(f"Missing axiom checks for {module}")
    for module in ("SelectedSite", "SelectedRange"):
        proof_policy(source("FP.Adapters." + module))
    if any(m.endswith("Tests") or m == "FP.Verification" for m in fp_modules):
        raise ValueError("Tests or audit module in the FP adapter import graph")
    consumer = ROOT / "examples/consumer"
    for name in ("Selected", "Schedules", "Binding"):
        if "Examples." + name not in imports(consumer / "Examples.lean"):
            raise ValueError(f"Downstream selector check {name} is missing")
        proof_policy(consumer / "Examples" / (name + ".lean"))
    matrix = EXAMPLES / "triangular/fp"
    if "SelectedSolve" not in imports(matrix / "Demo.lean"):
        raise ValueError("Selected triangular solve dropped from the FP build")
    proof_policy(matrix / "SelectedSolve.lean")
    if "#guard_msgs" not in (matrix / "SelectedSolve.lean").read_text():
        raise ValueError("Missing selected triangular solve axiom checks")
    sharing = {}
    for algorithm, shared in PORTABLE.items():
        for module in shared:
            path = EXAMPLES / algorithm / "shared" / (module + ".lean")
            if imports(path) not in [["NumericalAdapterCore"], ["TriangularProof"]]:
                raise ValueError(f"{module} must import only its shared proof or the neutral core")
            proof_policy(path)
            for side in ("fp", "floatlib"):
                shared_source(EXAMPLES / algorithm / side, module, path)
        for side in ("fp", "floatlib"):
            project = EXAMPLES / algorithm / side
            config = declaration(project / "lakefile.toml")
            check_pin(project, side)
            dependency = "fp-numerical-adapter" if side == "fp" else "floatlib-numerical-adapter"
            if {x["name"] for x in config["require"]} != {dependency}:
                raise ValueError(f"Unexpected consumer dependency: {project}")
            proof_policy(project / "Demo.lean")
            if algorithm == "rich":
                for proof in (project / "Demo.lean", project.parent / "shared/RichProof.lean"):
                    body = proof.read_text()
                    for schedule in ("sequential_sum", "tree_sum", "separate_dot", "fused_dot",
                                     "tree_dot", "separate_horner", "fused_horner", "mixed_sum",
                                     "triangular_backward"):
                        if not re.search(r"#print axioms [\w.]+\." + schedule + r"\b", body):
                            raise ValueError(f"Missing reported proof guard for {schedule} in {proof}")
                    if "#guard_msgs" not in body:
                        raise ValueError(f"Missing reported proof guards in {proof}")
        sharing[algorithm] = [str((EXAMPLES / algorithm / "shared" / (m + ".lean")).relative_to(ROOT))
                              for m in shared]
    for side, project in GRID.items():
        check_pin(project, side)
        grid = declaration(project / "lakefile.toml")
        deps = {r["name"]: r for r in grid["require"]}
        pin = core if side == "fp" else backend
        mathlib = next(r for r in pin["require"] if r["name"] == "mathlib")
        if set(deps) != {"mathlib", "numerical-adapters"} or deps["mathlib"] != mathlib:
            raise ValueError(f"Unexpected grid dependency at {project}")
        if (project / deps["numerical-adapters"]["path"]).resolve() != CORE.resolve():
            raise ValueError(f"Grid consumer must use the canonical package at {project}")
        if "GridProof" not in grid["defaultTargets"]:
            raise ValueError(f"Missing end-to-end proof at {project}")
        for module in ("Grid", "GridProof"):
            path = project.parent / "shared" / (module + ".lean")
            shared_source(project, module, path)
            proof_policy(path)
            if "#print axioms" not in path.read_text():
                raise ValueError(f"Missing axiom guards: {path}")
            for dep in imports(path):
                if dep != "Grid" and dep not in expected and not dep.startswith("Mathlib."):
                    raise ValueError(f"Nonportable dependency {dep} in {path}")
    check_pin(ABSTRACT, "fp")
    abstract = declaration(ABSTRACT / "lakefile.toml")
    if {r["name"] for r in abstract["require"]} != {"numerical-adapters"}:
        raise ValueError("Abstract consumer must depend only on the core")
    for module in ("TriangularProof", "TriangularDomain", "TriangularTests", "TriangularDomainTests"):
        path = ABSTRACT.parent / "shared" / (module + ".lean")
        shared_source(ABSTRACT, module, path)
        if module not in abstract["defaultTargets"]:
            raise ValueError(f"Abstract build omits {module}")
        proof_policy(path)
    for test in FLOATLIB_TESTS:
        proof_policy(test)
        if "#print axioms" not in test.read_text():
            raise ValueError(f"Missing axiom guards: {test}")
    return {"core_modules": sorted(modules), "floatlib_adapter_modules": sorted(fl_modules),
            "shared_algorithm_sources": sharing, "core_regressions": CORE_TESTS}

def check_archive(stream):
    """Check an exported source tree, independently of the development checkout."""
    allowed_hidden = {".gitignore", ".gitattributes", ".github"}
    required = {"FP.lean", "FP/Verification.lean", "FPAdapter.lean", "NumericalAdapterCore.lean",
                "IEEE754Coverage.md", "FP/Adapters/Version.lean", "FP/Adapters/VersionTests.lean",
                "FP/IEEE/Software/BasicText.lean", "FP/IEEE/Software/BasicTextTests.lean",
                "examples/consumer/Examples/Binding.lean",
                *(f"tests/softfloat/{name}" for name in
                  ("run.sh", "driver.c", "Driver.lean", "compare.py", "README.md")),
                "examples/consumer/Examples/Selected.lean", "examples/consumer/Examples/Schedules.lean",
                "examples/adapters/portable/triangular/fp/SelectedSolve.lean",
                "examples/adapters/portable/rich/shared/RichProof.lean",
                *(f"examples/adapters/portable/rich/{side}/{name}" for side in ("fp", "floatlib")
                  for name in ("Demo.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json")),
                "packages/numerical-adapters/lakefile.toml", "packages/fp-adapter/lakefile.toml",
                "packages/floatlib-adapter/lakefile.toml", "docs/Adapters.md",
                "docs/Binding.md", "packages/floatlib-adapter/Supplier.md",
                *(str(path.relative_to(ROOT)) for path in FLOATLIB_TESTS)}
    files = 0
    with tarfile.open(fileobj=stream, mode="r|") as archive:
        for entry in archive:
            path = Path(entry.name)
            if (path.is_absolute() or ".." in path.parts or "AGENTS.md" in path.parts
                    or any(part.startswith(".") and (i or part not in allowed_hidden)
                           for i, part in enumerate(path.parts))
                    or path.suffix in {".sqlite", ".sqlite3", ".db", ".bak"}
                    or entry.name.startswith("examples/adapters/compatibility/")):
                raise ValueError(f"Unexpected source archive entry {path}")
            if not (entry.isfile() or entry.isdir()):
                raise ValueError(f"Unexpected link or special file {path}")
            if entry.isfile():
                files += 1
                required.discard(entry.name)
    if required:
        raise ValueError(f"Missing public files {sorted(required)}")
    print(f"Source archive checked ({files} files)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--boundaries-only", action="store_true", help="Skip Lean builds")
    mode.add_argument("--check-archive", action="store_true",
                      help="Read a git archive tar stream from standard input")
    mode.add_argument("--core-only", action="store_true",
                      help="Build the abstract and rational examples using only the core and its mathlib pin")
    args = parser.parse_args()
    if args.check_archive:
        check_archive(sys.stdin.buffer)
        return
    if args.core_only:
        # A minimal source distribution need not contain either backend.
        for project in (ABSTRACT, GRID["fp"]):
            subprocess.run(["lake", "build"], cwd=project, check=True)
        return
    report = boundaries()
    print(json.dumps(report, indent=2), flush=True)
    if not args.boundaries_only:
        # The canonical core's build cache is shared, so keep pins sequential.
        subprocess.run(["lake", "build"], cwd=ABSTRACT, check=True)
        for side in ("fp", "floatlib"):
            subprocess.run(["lake", "build"], cwd=GRID[side], check=True)
            for algorithm in PORTABLE:
                project = EXAMPLES / algorithm / side
                print(f"Building {project.relative_to(ROOT)}", flush=True)
                subprocess.run(["lake", "build"], cwd=project, check=True)
            if side == "floatlib":
                for test in FLOATLIB_TESTS:
                    subprocess.run(["lake", "env", "lean", str(test)], cwd=project, check=True)
            # Run these source-identical, mathlib-only regressions at both pins.
            # Unlike the FP root verification target, they require neither backend.
            for module in CORE_TESTS:
                path = source("NumericalAdapters." + module)
                print(f"Checking {path.relative_to(ROOT)} at {side} pin", flush=True)
                subprocess.run(["lake", "env", "lean", str(path)], cwd=project, check=True)

if __name__ == "__main__":
    main()
