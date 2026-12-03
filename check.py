#!/usr/bin/env python3
"""Check the collected Lean sources using existing workspace dependencies."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    base = Path(__file__).resolve().parent
    parser.add_argument("modules", nargs="*", help="module names to check, defaulting to all")
    parser.add_argument("--project", type=Path,
                        default=base.parent / "semaev-last-fall-lean")
    parser.add_argument("--lean", default=shutil.which("lean"))
    args = parser.parse_args()
    if not args.lean:
        parser.error("Lean was not found; supply --lean /path/to/lean")
    project = args.project.resolve()
    packages = project / ".lake/packages"
    if not packages.is_dir():
        parser.error("Existing project dependency cache is missing")
    libraries = [project / ".lake/build/lib/lean"]
    libraries += sorted(p / ".lake/build/lib/lean" for p in packages.iterdir()
                        if (p / ".lake/build/lib/lean").is_dir())
    source = base / "lean"
    sources = {p.stem: p for p in sorted(source.glob("*.lean"))}
    modules = args.modules or list(sources)
    for module in modules:
        if module not in sources:
            parser.error(f"unknown local module {module}")
    dependencies = {
        module: [
            imported for line in re.findall(r"^import\s+([^\n]+)", path.read_text(), re.M)
            for imported in line.split("--", 1)[0].split() if imported in sources
        ]
        for module, path in sources.items()
    }
    imported_modules = {dep for deps in dependencies.values() for dep in deps}
    with tempfile.TemporaryDirectory(prefix="sqdh-lean-") as build:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libraries]))
        subprocess.run([args.lean, "--version"], check=True, env=env, cwd=source)
        checks = {}
        visiting = set()

        def check(module):
            if module in checks:
                return checks[module]
            if module in visiting:
                parser.error(f"cyclic local imports involving {module}")
            visiting.add(module)
            prereqs = [check(dep) for dep in dependencies[module]]
            if all(prereqs):
                path = sources[module]
                command = [args.lean, path.name]
                if module in imported_modules:
                    command.extend(["-o", str(Path(build) / (module + ".olean"))])
                print(f"Checking {path.name}", flush=True)
                checks[module] = subprocess.run(command, cwd=source, env=env).returncode == 0
            else:
                checks[module] = False
            visiting.remove(module)
            return checks[module]

        for module in modules:
            check(module)
        failures = [sources[module].name for module, passed in checks.items() if not passed]
    if failures:
        print("Failed: " + ", ".join(failures), file=sys.stderr)
        return 1
    print("All collected Lean source files passed.")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
