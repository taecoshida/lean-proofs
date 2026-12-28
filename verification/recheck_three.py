"""Check the Lean 4.37.1 proof export in the environment set by recheck-three.sh."""
import argparse
import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

GROUPS = {
    "multi": ("CommonFamily", 64, "universal long multi"),
    "kernel": ("AllSubsets", 61, "program panel wire schedule kernel"),
    "seeds": ("FiniteCrossing", 71, "bernoulli merger density seeds"),
    "shore": ("PinnedGap", 214, "pins ordered transfer unpin links bernoulli merger density seeds shore"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def targets(suite):
    module, total, group = GROUPS[suite]
    index = json.loads(Path(__file__).with_name("extension-checks.json").read_text())
    jobs = {j["name"]: j for j in index["jobs"]}
    names = [name for g in group.split() for report in jobs[g]["reports"]
             for ns in report["by_file"].values() for name in ns]
    if suite == "shore":
        # The original supplement predates the extension index.
        names.extend(["PinnedSource.palette_size", "PinnedSource.separate",
                      "PinnedSource.error_bound", "PinnedSource.comparison"])
    if len(names) != total or len(set(names)) != total:
        raise ValueError(f"Expected {total} distinct targets for {suite}")
    return module, sorted(names)


def inventory(export, names):
    # Stream Lean export 3.1.0. Only the name table and declaration headers
    # are needed to check coverage. Both checkers read all proof terms.
    index = {0: ""}
    need = set(names)
    axioms = set()
    kinds = Counter()
    digest = hashlib.sha256()
    with export.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                part = obj["str"] if "str" in obj else obj["num"]
                parent = index[part["pre"]]
                tail = part["str"] if "str" in part else str(part["i"])
                index[obj["in"]] = (parent + "." if parent else "") + tail
            elif line.startswith((b'{"thm":', b'{"def":', b'{"axiom":', b'{"opaque":')):
                ((kind, obj),) = json.loads(line).items()
                name = index[obj["name"]]
                if kind == "axiom":
                    axioms.add(name)
                if name in need:
                    kinds[kind] += 1
                    need.remove(name)
    if need or axioms != ALLOWED or set(kinds) - {"thm", "def"}:
        raise ValueError((need, axioms, kinds))
    print(dict(kinds), sorted(axioms), export.stat().st_size, digest.hexdigest(), flush=True)


def replay(folder, suite):
    module, names = targets(suite)
    export = folder / "proofs.export"
    with export.open("wb") as stream:
        subprocess.run(["leanexport", module, "--", *names], stdout=stream, check=True)
    inventory(export, names)
    subprocess.run(["leanchecker", "--from-export", str(export)], check=True)
    config = dict(use_stdin=False, export_file_path=str(export),
                  permitted_axioms=sorted(ALLOWED), unpermitted_axiom_hard_error=True,
                  num_threads=3, nat_extension=True, string_extension=True)
    path = folder / "nanoda.json"
    path.write_text(json.dumps(config))
    subprocess.run(["nanoda_bin", str(path)], check=True)
    config["permitted_axioms"] = []
    path.write_text(json.dumps(config))
    control = subprocess.run(["nanoda_bin", str(path)], capture_output=True, text=True)
    if control.returncode == 0 or "unpermitted axiom" not in control.stdout + control.stderr:
        raise RuntimeError(f"Unexpected negative control: {control}")
    print(f"{suite}: both checkers accepted, empty allowlist rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=GROUPS)
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp).resolve(), parser.parse_args().suite)
