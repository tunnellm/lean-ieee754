#!/usr/bin/env python3
"""Export the checked portable Horner demos with their public source dependencies."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from check_adapters import EXAMPLES, imports, source

HORNER = EXAMPLES / "horner"
EXTERNAL = ("Mathlib.", "Batteries.", "Lean.", "Std.")


def sources(side):
    """Resolve imports in the same locations as the portable consumer."""
    bounds = "FPFormatBounds" if side == "fp" else "FloatLibFormatBounds"
    local = {
        "Consumer": HORNER / side / "Demo.lean",
        "HornerProof": HORNER / "shared/HornerProof.lean",
        bounds: EXAMPLES / "bindings" / side / (bounds + ".lean"),
    }
    external = EXTERNAL if side == "fp" else EXTERNAL + ("FloatLib.",)
    todo = ["Consumer"]
    selected = {}
    while todo:
        module = todo.pop()
        if module in selected or module.startswith(external):
            continue
        path = local.get(module, source(module))
        if not path.is_file() or not path.resolve().is_relative_to(ROOT):
            raise ValueError(f"Missing or nonlocal source for {module}")
        if path.relative_to(ROOT).parts[0] not in {
                "NumericalAdapters", "NumericalAdapters.lean", "NumericalAdapterCore.lean",
                "FP", "FPAdapter.lean", "packages"} and path not in local.values():
            raise ValueError(f"Unexpected dependency {path}")
        selected[module] = path
        todo.extend(imports(path))
    return selected


def export(args):
    if args.out.exists():
        raise ValueError("Use a new output directory. Existing files are never overwritten.")
    files = {}
    generated = {}
    pins = {}
    for side in ("fp", "floatlib"):
        modules = sources(side)
        toolchain = HORNER / side / "lean-toolchain"
        files[side + "/lean-toolchain"] = toolchain
        for name, path in modules.items():
            files[f"{side}/{name.replace('.', '/')}.lean"] = path
        for name in ("LICENSE", "NOTICE"):
            if (ROOT / name).is_file():
                files[f"{side}/{name}"] = ROOT / name
        config = ROOT / ("lakefile.toml" if side == "fp" else "packages/floatlib-adapter/lakefile.toml")
        deps = tomllib.loads(config.read_text())["require"]
        pins[side] = {"lean": toolchain.read_text().strip()}
        lines = [f'name = "{side}Horner"', 'defaultTargets = ["Consumer"]']
        for dep in deps:
            if dep["name"] not in {"mathlib", "floatlib"}:
                continue
            pins[side][dep["name"]] = dep["rev"]
            lines.extend(["", "[[require]]", f'name = "{dep["name"]}"'])
            local = args.local_fp_mathlib if side == "fp" else (
                args.local_floatlib if dep["name"] == "floatlib" else None)
            if local:
                revision = subprocess.check_output(
                    ["git", "-C", str(local), "rev-parse", "HEAD"], text=True).strip()
                if revision != dep["rev"]:
                    raise ValueError(f"{local} has revision {revision}, expected {dep['rev']}")
                lines.append("path = " + json.dumps(str(local.resolve())))
            else:
                lines.extend([f'git = "{dep["git"]}"', f'rev = "{dep["rev"]}"'])
        lines.extend(["", "[[lean_lib]]", 'name = "Consumer"',
                      "roots = " + json.dumps(sorted(modules))])
        generated[side + "/lakefile.toml"] = "\n".join(lines) + "\n"
    files["README.md"] = Path(__file__).resolve().with_name("README.md")
    args.out.mkdir(parents=True)
    index = {}
    for dest, path in sorted(files.items()):
        data = path.read_bytes()
        target = args.out / dest
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        index[dest] = {"source": str(path.relative_to(ROOT)),
                       "sha256": hashlib.sha256(data).hexdigest()}
    for dest, content in generated.items():
        (args.out / dest).write_text(content)
    (args.out / "sources.json").write_text(json.dumps({"pins": pins, "sources": index}, indent=2) + "\n")
    print(f"Exported {len(index)} files with source hashes to {args.out}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--local-fp-mathlib", type=Path)
    parser.add_argument("--local-floatlib", type=Path)
    export(parser.parse_args())
