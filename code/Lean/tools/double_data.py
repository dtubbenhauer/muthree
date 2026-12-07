"""Translate the submitted Laurent entries literally. Run with --check to audit."""
import argparse
import json
from pathlib import Path


project = Path(__file__).resolve().parents[1]
source = project.parent / "binary-double-tables.json"
target = project / "MuThree/DoubleData.lean"


def lean_list(entries):
    return "[" + ", ".join(map(str, entries)) + "]"


def transitions(row):
    return lean_list(
        f"({state}, {degree}, {coefficient})"
        for state, polynomial in sorted(row.items(), key=lambda entry: int(entry[0]))
        for degree, coefficient in polynomial
    )


def rows(name, values):
    entries = ",\n    ".join(transitions(row) for row in values)
    return (f"def {name} (i : State) : List Term :=\n"
            f"  (#[\n    {entries}] : Array (List Term))[i.val]'(i.isLt)")


def generate(data):
    size = len(data["states"])
    assert size == 23
    sections = [
        "import Std\n\n/-! Literal Laurent entries of the manuscript's binary-double-tables.json.\n"
        "Regenerate with tools/double_data.py. Each triple is (target, exponent, multiplicity).\n"
        "Right cap terms use a dummy target. -/",
        "namespace MuThree.Double",
        "abbrev State := Fin 23\nabbrev Term := State × Int × Nat",
        "def suffixPotential (i : State) : Int :=\n  (#" + lean_list(data["suffix"]) +
        " : Array Int)[i.val]'(i.isLt)",
        'def leftCap : List Term := ' + transitions(data['left']),
        rows('rightCap', [{"0": data["right"][str(i)]} for i in range(size)]),
    ]
    for name, matrix in data["matrix"].items():
        sections.append(rows('matrix' + name, [matrix[str(i)] for i in range(size)]))
    return "\n\n".join(sections + ["end MuThree.Double\n"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    expected = generate(json.loads(source.read_text()))
    if check:
        if target.read_text() != expected:
            raise SystemExit(f"{target.name} differs from the submitted data")
    else:
        target.write_text(expected)
