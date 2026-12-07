"""Replay the project and audit its published statement index, data and imports."""
import argparse
import csv
import hashlib
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path


project = Path(__file__).resolve().parents[1]
source = project.parents[1] / "main.tex"
source_hash = "fbe32161f5314731ba9c7756e5ca2e6f1bede201a526f9fc599d412c1116501d"


def fail(message):
    raise SystemExit(message)


def check_index():
    if hashlib.sha256(source.read_bytes()).hexdigest() != source_hash:
        fail("The manuscript has changed. Recheck the source locations and statements.")
    # In this source all five statement environments share the equation
    # counter. The sole numbered gather has one row.
    numbered = re.compile(r"^\\begin\{(lemma|theorem|definition|example|remark|equation|gather)\}"
                          r"(?:\\label\{([^}]+)\})?")
    section = subsection = number = 0
    appendix = False
    actual = []
    illustrations = []
    for i, line in enumerate(source.read_text().splitlines(), 1):
        if line == r"\appendix":
            appendix = True
            section = 0
        elif line.startswith(r"\section{"):
            section += 1
            subsection = number = 0
        elif line.startswith(r"\subsection{"):
            subsection += 1
            number = 0
        elif match := numbered.match(line):
            number += 1
            sec = chr(64 + section) if appendix else str(section)
            identifier = f"{sec}{chr(64 + subsection)}.{number}"
            if match[1] in {"example", "remark", "definition"}:
                illustrations.append((identifier, i))
            if match[1] in {"lemma", "theorem"}:
                actual.append((identifier, str(i), match[1], match[2] or "-"))
    with (project / "COVERAGE.tsv").open() as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    if actual != [(r["statement"], r["line"], r["kind"], r["label"]) for r in rows]:
        fail("The coverage index and the manuscript declarations differ.")
    outside = [r for r in rows if r["status"] == "outside-scope"]
    if [(r["kind"], r["label"]) for r in outside] != [("lemma", "L:Optimal")]:
        fail("Expected exactly the square-root estimate outside the formalized inventory")
    indexed = [r for r in rows if r["status"] != "outside-scope"]
    if Counter(r["kind"] for r in indexed) != {"theorem": 6, "lemma": 33}:
        fail("The formalization inventory must contain six theorems and 33 lemmas")
    if any(r["status"] not in {"relative", "partial", "open"} for r in indexed):
        fail("Unrecognized coverage status")
    with_registers = []
    for path in sorted(project.glob("FIDELITY-*.tsv")):
        with path.open() as handle:
            with_registers.extend(list(csv.reader(handle, delimiter="\t"))[1:])
    for name, line in illustrations:
        matches = [entry for entry in with_registers if entry and
                   (entry[0] == name or entry[0].startswith(name + " "))]
        if not matches:
            fail(f"Missing source audit for {name} at line {line}")
        if not any(f"main.tex:{line}" in entry[1].split(", ") for entry in matches):
            fail(f"Source line {line} for {name} is outside its registered locations")
    print(f"Matched all {len(illustrations)} numbered definitions, examples and remarks to source audit entries.", flush=True)
    print("Lemma 4I.1 (square-root estimate) is outside the formalized inventory.", flush=True)
    return indexed


def check_fidelity(coverage):
    """Require one detailed register and actual Lean endpoints for every numbered result."""
    registers = {f"FIDELITY-{section}.tsv" for section in ("23", "4", "157", "6")}
    detailed = {}
    for name in sorted(registers):
        with (project / name).open() as handle:
            rows = csv.reader(handle, delimiter="\t")
            next(rows)
            detailed[name] = [row[0] for row in rows if row]
    with (project / "FIDELITY.tsv").open() as handle:
        table = csv.DictReader(handle, delimiter="\t")
        columns = ["statement", "detailed_register", "core_declarations", "application_declarations"]
        if table.fieldnames != columns:
            fail("Unexpected FIDELITY.tsv header")
        entries = list(table)
    expected = [r["statement"] for r in coverage]
    actual = [r["statement"] for r in entries]
    if len(set(expected)) != len(expected) or len(set(actual)) != len(actual):
        fail("Duplicate statement ID in COVERAGE.tsv or FIDELITY.tsv")
    if set(actual) != set(expected):
        fail(f"FIDELITY.tsv IDs differ from COVERAGE.tsv: "
             f"missing {sorted(set(expected) - set(actual))}, extra {sorted(set(actual) - set(expected))}")
    name_pattern = re.compile(r"MuThree(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
    for row in entries:
        statement = row["statement"]
        register = row["detailed_register"]
        if register not in detailed:
            fail(f"{statement}: unknown detailed register {register}")
        if not any(title == statement or title.startswith(statement + " ") for title in detailed[register]):
            fail(f"{statement}: missing entry in {register}")
        if None in row or any(row[field] is None for field in columns):
            fail(f"{statement}: malformed FIDELITY.tsv row")
        names = (row["core_declarations"] + " " + row["application_declarations"]).split()
        if not names or len(names) != len(set(names)) or any(not name_pattern.fullmatch(n) for n in names):
            fail(f"{statement}: missing, duplicated or invalid qualified Lean declaration")
    print(f"Matched all {len(entries)} numbered statements to their detailed fidelity registers.", flush=True)
    return entries


def check_declarations(entries, column, cwd, aggregate):
    names = sorted({name for row in entries for name in row[column].split()})
    commands = "\n".join([f"import {aggregate}", *(f"#print axioms {name}" for name in names), ""])
    result = subprocess.run(["lake", "env", "lean", "-j1", "--stdin"], cwd=cwd, text=True,
                            input=commands, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        fail(f"Lean declaration audit failed after importing {aggregate}:\n{result.stdout}")
    reports = re.findall(r"^'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                         result.stdout, re.M)
    if Counter(name for name, _ in reports) != Counter(names):
        fail(f"Incomplete Lean axiom reports after importing {aggregate}:\n{result.stdout}")
    allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}
    for name, printed in reports:
        axioms = {axiom.strip() for axiom in printed.split(",") if axiom.strip()}
        if extra := axioms - allowed:
            fail(f"{name}: disallowed axiom dependencies {sorted(extra)}")
    print(f"Verified all {len(names)} distinct FIDELITY.tsv declarations in {aggregate} with #print axioms.",
          flush=True)


def check_imports():
    lean_files = [project / "BinaryRail.lean", project / "MuThree.lean", project / "WebReduction.lean"]
    for folder in ["MuThree", "WebMu", "WebReduction"]:
        lean_files += sorted((project / folder).rglob("*.lean"))
    modules = {".".join(p.relative_to(project).with_suffix("").parts): p for p in lean_files}
    seen = set()
    pending = ["MuThree"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        deps = re.findall(r"^import\s+([A-Za-z0-9_.]+)", modules[name].read_text(), re.M)
        pending.extend(dep for dep in deps if dep in modules)
    if missing := sorted(modules.keys() - seen):
        fail("These sources are outside the default import: " + ", ".join(missing))
    print(f"Default import covers all {len(seen)} project and companion modules.", flush=True)


def check_companion(directory, receipts, subdir):
    hashes = {}
    for entry in (directory / receipts).read_text().splitlines():
        checksum, filename = entry.split("  ", 1)
        hashes[filename] = checksum
    actual = {str(p.relative_to(directory)): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in (directory / subdir).rglob("*.lean")}
    if actual != hashes:
        fail("Companion files differ from " + str(receipts))


def check_application_sources():
    app = project / "Applications"
    names = {p.stem for p in (app / "Applications").glob("*.lean")}
    used = set()
    queue = [app / "Applications.lean"]
    while queue:
        path = queue.pop()
        for name in re.findall(r"^import Applications\.(\w+)", path.read_text(), re.M):
            if name not in used:
                used.add(name)
                queue.append(app / "Applications" / (name + ".lean"))
    if used != names:
        fail("Modules outside Applications.lean: " + ", ".join(sorted(names - used)))
    import json
    lock = json.loads((app / "lake-manifest.json").read_text())
    pin = "49af9b7fd7e19db08a946b5bd08d1a5bc39dfd3d"
    libs = {pkg["name"]: pkg for pkg in lock["packages"]}
    if libs["mathlib"]["rev"] != pin or libs["muThree"]["dir"] != "..":
        fail("Unexpected Mathlib revision or core project path")
    check_companion(app, "companion.sha256", "Guralnick")
    print(f"Mathlib application import covers {len(used)} modules; dependency pin and companion hashes verified.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-complete", action="store_true",
                        help="return status 2 if any indexed statement is still open or partial")
    parser.add_argument("--core-only", action="store_true",
                        help="build the Std project alone; omit claims that depend on Mathlib")
    parser.add_argument("--source-only", action="store_true",
                        help="audit the entire source index, imports, dependency pins and finite data without building Lean")
    options = parser.parse_args()
    if options.source_only and (options.require_complete or options.core_only):
        parser.error("--source-only is a separate check and does not build Lean")
    if not __debug__:
        parser.error("the source checks require Python assertions (run without -O)")
    if options.core_only and options.require_complete:
        parser.error("--require-complete includes the Mathlib application audit")
    pin = "leanprover/lean4:v4.22.0-rc2"
    if any((d / "lean-toolchain").read_text().strip() != pin for d in (project, project / "Applications")):
        fail("Unexpected Lean toolchain for this proof inventory")
    rows = check_index()
    entries = check_fidelity(rows)
    check_companion(project, "tools/companion.sha256", "WebMu")
    check_imports()
    if not options.core_only:
        check_application_sources()
    if options.require_complete or options.source_only:
        for figure in ("seven_figure.py", "flower_figure.py"):
            subprocess.run([sys.executable, "-E", "-B", str(project / "tools" / figure)], check=True)
    for args in [[sys.executable, "-B", "tools/double_data.py", "--check"],
                 [sys.executable, "-B", "tools/fragment_data.py", "--check"],
                 [sys.executable, "-B", "tools/strip_pieces.py"],
                 [sys.executable, "-B", "tools/small_webs.py", "--check"]]:
        subprocess.run(args, cwd=project, check=True)
    if options.source_only:
        print("Source, dependency and finite-data checks passed. Lean compilation requires the full replay.")
        return 0
    for args in [["lake", "build"], ["lake", "env", "lean", "tools/Audit.lean"]]:
        subprocess.run(args, cwd=project, check=True)
    check_declarations(entries, "core_declarations", project, "MuThree")
    if options.core_only:
        print("Only the Std project was replayed. The full coverage table also uses the Mathlib application.")
        return 0
    for args in [["lake", "build"], ["lake", "env", "lean", "Audit.lean"]]:
        subprocess.run(args, cwd=project / "Applications", check=True)
    check_declarations(entries, "application_declarations", project / "Applications", "Applications")
    for kind in ["theorem", "lemma"]:
        counts = Counter(r["status"] for r in rows if r["kind"] == kind)
        print(f"{kind}: " + ", ".join(f"{counts[key]} {key}" for key in ("relative", "partial", "open")))
    remaining = [r["statement"] for r in rows if r["status"] != "relative"]
    if options.require_complete and remaining:
        print("Remaining manuscript statements: " + ", ".join(remaining), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
