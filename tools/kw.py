"""Inspect the portable KW proof package and check its Lean entry points (Python 3.11+)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
RELEASE_MODULES = {
    "KWSeed": ("lean", ["Init", "AdmissibleDataFixture"]),
    "KWTwoStrandReference": ("lean", ["Init", "KWReferenceCurvatureGoal"]),
    "KWFixedProfiles": ("lean", ["Init", "KWReferenceCurvatureGoal"]),
    "KWBoundaryModel": ("lean", ["Init", "KWFixedProfiles"]),
    "KWOrdinaryRates": ("lean", ["Init", "KWBoundaryModel"]),
    "KWBoundaryGauge": ("lean", ["Init", "KWBoundaryModel"]),
    "KWBoundaryField": ("lean", ["Init", "KWBoundaryGauge"]),
    "KWBoundaryCorner": ("lean", ["Init", "KWBoundaryField"]),
    "KWBoundaryComparison": ("lean", ["Init", "KWFixedProfiles"]),
    "KWBentCorner": ("lean", ["Init", "A3ApproximationKnotBound", "FermiConnectionJets", "KnotJetAssembly"]),
    "KWBentTrace": ("lean", ["Init", "KWBoundaryComparison"]),
    "KWChargeOneCorner": ("lean", ["Init", "KWBoundaryCorner", "KWBentCorner", "KWBentTrace"]),
    "KWComparisonGauge": ("lean", ["Init", "KWFiniteBoundary"]),
    "KWFiniteBoundary": ("lean", ["Init", "KWChargeOneCorner"]),
    "OneStrandBend": ("examples", ["Init", "KWTwoStrandReference"]),
}
MATHLIB_ADAPTATIONS = ("Norm517", "Input3MathlibAddCircleMulti")
SNAPSHOT_LICENSE_LINE = b"Released under Apache 2.0 license as described in the file LICENSE."
RELEASE_LICENSE_LINE = (
    b"KW contributors modified this file. See ../notices/mathlib-LICENSE for the Apache 2.0 license "
    b"and ../notices/README.md for the changes."
)


def load(name):
    return json.loads((ROOT / name).read_bytes())


def search_words(value):
    unbroken = re.findall(r"[^\W_]+", value.casefold())
    value = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", value)
    return set(unbroken).union(re.findall(r"[^\W_]+", value.casefold()))


def find_interfaces(query, as_json):
    """Search the curated paper-to-Lean index without loading the compiled module graph."""
    phrase = " ".join(query)
    words = search_words(phrase)
    check(words, "Enter a mathematical term or Lean name.")
    entries = load("proof/interfaces.json")["entries"]
    matches = []
    for entry in entries:
        text = " ".join(entry[key] for key in ("symbol", "module", "title", "summary"))
        if words <= search_words(text) or phrase.casefold() == entry["symbol"].casefold():
            matches.append(entry)
    if as_json:
        print(json.dumps(matches, indent=2))
    elif matches:
        for entry in matches:
            sections = ", ".join(map(str, entry["paper_sections"]))
            print(f"{entry['symbol']}  ({entry['title']})")
            print(f"  {entry['source']}:{entry['line']} | paper section(s) {sections}")
            print(f"  {entry['summary']}")
    else:
        print("No matching interface. For the full source tree, search lean/ or proof/routes.json.")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def replace_license_line(data, old, new):
    header, end, body = data.partition(b"-/")
    check(header.startswith(b"/-") and end and header.splitlines().count(old) == 1,
          "Expected one license line in the opening Lean comment")
    return header.replace(old, new, 1) + end + body


def inside(root, relative):
    path = (root / relative).resolve()
    check(path.is_relative_to(root.resolve()), f"Path outside package: {relative}")
    return path


def filename(name):
    check(re.fullmatch(r"[A-Za-z0-9_']+(\.[A-Za-z0-9_']+)*", name), f"Invalid module name {name}")
    return name.replace(".", "/") + ".olean"


def dependencies(modules, root):
    order, active, seen = [], set(), set()

    def visit(name):
        if name in seen:
            return
        check(name not in active and name in modules, f"Invalid import at {name}")
        active.add(name)
        for dep in modules[name]["imports"]:
            visit(dep)
        active.remove(name)
        seen.add(name)
        order.append(name)
    visit(root)
    return order


def verify():
    files = load("CHECKSUMS.json")
    for name, pin in files.items():
        check(digest(inside(ROOT, name)) == pin, "File mismatch: " + name)
    modules = load("proof/modules.json")
    reached = set()
    for route, name in [("domain", "KWExistentialMinimum"), ("curvature", "KWReferenceCurvatureGoal")]:
        used = set(dependencies(modules, name))
        check(used == {n for n, r in modules.items() if route in r["routes"]}, "Route mismatch: " + route)
        reached.update(used)
    check(reached == modules.keys(), "Module outside both endpoints")
    for name, row in modules.items():
        if "source" in row:
            source = row["source"]
            check(files.get(source["path"]) == source["sha256"], "Source pin mismatch: " + name)
            if name in MATHLIB_ADAPTATIONS:
                release = inside(ROOT, source["path"]).read_bytes()
                snapshot = replace_license_line(release, RELEASE_LICENSE_LINE, SNAPSHOT_LICENSE_LINE)
                check(hashlib.sha256(snapshot).hexdigest() == source.get("snapshot_sha256"),
                      "Historical producer source mismatch: " + name)
    check(sorted(n for n,r in modules.items() if r["kind"]=="project" and "source" not in r)
          == load("proof/source-gaps.json"), "Source gap inventory mismatch")
    print(f"{len(files):,} files match their hashes. Both endpoint import closures match the inventory.")


def install(assets, cache):
    parts, modules = load("proof/replay-parts.json"), load("proof/modules.json")
    expected = {filename(n): (r["kind"], r["object_sha256"]) for n,r in modules.items() if r["kind"]!="toolchain"}
    check(not cache.exists(), "Choose a new cache directory. An existing cache can be used directly with seed or endpoints.")
    cache.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache.parent) as tmp:
        staged = Path(tmp) / "objects"
        for part in parts:
            path = inside(assets, part["name"])
            check(digest(path) == part["sha256"], f"Part mismatch: {path.name}")
            with ZipFile(path) as archive:
                for entry in archive.infolist():
                    item = expected.pop(entry.filename, None)
                    check(item is not None, "Unexpected or duplicate object: " + entry.filename)
                    kind, pin = item
                    target = inside(staged / kind, entry.filename)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with archive.open(entry) as src, target.open("xb") as out:
                        shutil.copyfileobj(src, out)
                    check(digest(target)==pin, "Object mismatch: " + entry.filename)
        check(not expected, f"{len(expected)} objects absent from assets")
        staged.rename(cache)
    print("Verified object cache:", cache)


def find_lean(executable):
    lean = shutil.which(executable)
    check(lean, "Lean 4.19.0 executable not found")
    lean = str(Path(lean).resolve())
    version = subprocess.check_output([lean, "--version"], text=True)
    check(re.search(r"version 4\.19\.0\b", version), "Unexpected toolchain: " + version)
    return lean


def headers(executable):
    lean = find_lean(executable)
    rows = load("proof/modules.json")
    expected = {n:r["imports"] for n,r in rows.items() if r["kind"]=="project" and "source" in r}
    expected.update({name: deps for name, (_, deps) in RELEASE_MODULES.items()})
    for directory in ("lean", "examples"):
        run = subprocess.run([lean, "--run", "checks/Imports.lean", directory], cwd=ROOT, env=dict(os.environ,LEAN_PATH=""),
                             capture_output=True, check=True, text=True, encoding="utf8")
        for line in run.stdout.splitlines():
            name, dependencies = line.split("\t")
            check(expected.pop(name, None)==dependencies.split(), "Source import mismatch: "+name)
    check(not expected, "Source headers missing: "+", ".join(expected))
    print("Historical source headers match the selected objects. Release source imports match their declarations.")


def compiled(mode, cache, executable):
    verify()
    lean = find_lean(executable)
    sysroot = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip()).resolve()
    modules = load("proof/modules.json")
    roots = ["AdmissibleDataFixture"] if mode == "seed" else ["KWExistentialMinimum", "KWReferenceCurvatureGoal"]
    required = dict.fromkeys(n for root in roots for n in dependencies(modules, root))
    for kind in (("upstream",) if mode=="seed" else ("upstream","project")):
        directory = cache / kind
        allowed = {filename(n) for n,r in modules.items() if r["kind"]==kind}
        check(all(p.relative_to(directory).as_posix() in allowed for p in directory.rglob("*.olean")),
              "Unexpected compiled module in " + str(directory))
    for name in required:
        row = modules[name]
        if mode == "seed" and row["kind"] == "project":
            continue
        base = sysroot / "lib/lean" if row["kind"]=="toolchain" else cache / row["kind"]
        obj = base / filename(name)
        check(obj.is_file() and digest(obj)==row["object_sha256"], "Missing or incompatible compiled module: " + name)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        paths = [out, cache / "upstream"]
        if mode != "seed":
            paths.append(cache / "project")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), LEAN_SYSROOT=str(sysroot))
        if mode == "kernel":
            marker = False
            with subprocess.Popen([lean, "-t", "0", "--run", "checks/KernelReplay.lean"], cwd=ROOT,
                                  env=env, stdout=subprocess.PIPE, text=True, encoding="utf8") as process:
                for line in process.stdout:
                    print(line, end="", flush=True)
                    marker |= "KERNEL_REPLAY_OK" in line.split()
                check(process.wait() == 0, "Kernel replay failed")
            check(marker, "Kernel replay did not reach its success marker")
            return
        def build(name):
            obj = out / filename(name)
            subprocess.run([lean, "-t", "0", "-o", str(obj), name + ".lean"],
                           cwd=ROOT/"lean", env=env, check=True)
            if name in modules and modules[name].get("source",{}).get("evidence")=="reproduced-object":
                check(digest(obj)==modules[name]["object_sha256"], "Recompiled object mismatch: "+name)
        if mode == "seed":
            project = [n for n in required if modules[n]["kind"]=="project"]
            for name in [*project, "KWSeed"]:
                build(name)
            print(f"Rebuilt the {len(project)} project dependencies and KWSeed from source.")
        else:
            for name in [*roots, "KWTwoStrandReference", "KWFixedProfiles",
                         "KWBoundaryModel", "KWBoundaryGauge", "KWBoundaryField", "KWBoundaryCorner",
                         "KWBoundaryComparison", "KWBentCorner", "KWBentTrace", "KWChargeOneCorner",
                         "KWFiniteBoundary", "KWComparisonGauge", "KWOrdinaryRates"]:
                build(name)
            consumers = {
                "checks/Endpoints.lean": ["KWExistentialSource.exists_valid_scalar_minimum_kw_target",
                                          "KWReferenceCurvature.exists_valid_scalar_minimum_kw_target",
                                          "KWReferenceCurvature.reference_with_error",
                                          "KWTwoStrandReference.reference_minimum",
                                          "KWTwoStrandReference.one_strand_reference",
                                          "KWTwoStrandReference.genuinely_bent"],
                "examples/OneStrandBend.lean": ["KWScaffold.one_strand_bend"],
                "checks/FixedProfiles.lean": ["KWFixedProfiles.minimum"],
                "checks/BoundaryComparison.lean": [
                    "KWBoundaryModel.model_equations", "KWBoundaryModel.static_gauge",
                    "KWBoundaryModel.scalar_barrier", "KWBoundaryModel.scalar_gradient",
                    "KWBoundaryModel.static_field", "KWBoundaryComparison.fixed_profiles",
                    "KWBoundaryConsumer.genuinely_bent"],
                "checks/BoundaryCorner.lean": [
                    "KWBoundaryCorner.smooth_at_front", "KWBoundaryCorner.agrees",
                    "KWBoundaryCorner.static_transverse", "KWBoundaryCorner.static_trace"],
                "checks/FiniteBoundary.lean": [
                    "KWBentCorner.regularSet_open", "KWBentCorner.front_mem",
                    "KWBentCorner.spin_smooth", "KWBentCorner.spin_agrees",
                    "KWBentCorner.normal_analytic", "KWBentCorner.physical_series",
                    "KWBentTrace.front_smooth", "KWBentTrace.model_agrees",
                    "KWBentTrace.uniform_trace", "KWBentTrace.trace_of_good",
                    "KWBentTrace.fixed_profiles", "KWChargeOneCorner.model_agrees",
                    "KWChargeOneCorner.model_analytic", "KWChargeOneCorner.comparison_analytic",
                    "KWChargeOneCorner.approximation_identity", "KWChargeOneCorner.comparison_smooth",
                    "KWChargeOneCorner.comparison_front", "KWFiniteBoundary.fermi_norm",
                    "KWFiniteBoundary.explicit_estimate", "KWFiniteBoundary.fixed_profiles",
                    "KWFiniteBoundaryConsumer.genuinely_bent"],
                "checks/ComparisonGauge.lean": [
                    "KWComparisonGauge.physical_comparison", "KWComparisonGauge.background_error",
                    "KWComparisonGauge.change_background", "KWComparisonGauge.correction_gauge",
                    "KWComparisonGauge.full_gauge", "KWComparisonGauge.full_defect",
                    "KWComparisonGauge.fixed_profiles", "KWComparisonGaugeConsumer.genuinely_bent"],
                "checks/OrdinaryRates.lean": [
                    "KWOrdinaryRates.scalar_barrier", "KWOrdinaryRates.quadratic_lower",
                    "KWOrdinaryRates.thin_jets", "KWOrdinaryRates.compact_jets",
                    "KWOrdinaryRatesConsumer.midpoint", "KWOrdinaryRatesConsumer.no_cubic"],
            }
            for source, declarations in consumers.items():
                run = subprocess.run([lean, "-t", "0", source], env=env, cwd=ROOT,
                                     check=True, capture_output=True, text=True, encoding="utf8")
                for decl in declarations:
                    found = re.search(re.escape("'"+decl+"' depends on axioms:")+"\\s*\\[([^\\]]+)\\]", run.stdout)
                    check(found and {s.strip() for s in found[1].split(",")} == {"propext","Quot.sound","Classical.choice"},
                          "Unexpected axiom report for " + decl)
                print(run.stdout.strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command")
    sub.add_parser("verify")
    sub.add_parser("headers").add_argument("--lean", default="lean")
    mod = sub.add_parser("module")
    mod.add_argument("name")
    search = sub.add_parser("find", help="search mathematical terms and Lean names in the interface index")
    search.add_argument("terms", nargs="+")
    search.add_argument("--json", action="store_true", help="emit matching entries as a JSON array")
    unpack = sub.add_parser("unpack")
    unpack.add_argument("assets", type=Path)
    unpack.add_argument("cache", type=Path)
    for mode in ("seed","endpoints","kernel"):
        p = sub.add_parser(mode)
        p.add_argument("cache", type=Path)
        p.add_argument("--lean", default="lean")
    args = parser.parse_args()
    if args.command in (None,"verify"):
        verify()
    elif args.command == "headers":
        headers(args.lean)
    elif args.command == "find":
        find_interfaces(args.terms, args.json)
    elif args.command == "module":
        modules = load("proof/modules.json")
        for name, (directory, imports) in RELEASE_MODULES.items():
            source = f"{directory}/{name}.lean"
            modules[name] = {"kind": "release source", "imports": imports,
                             "source": {"path": source, "sha256": digest(ROOT / source)}}
        check(args.name in modules, "Unknown module: " + args.name)
        row = modules[args.name]
        print(json.dumps({**row,"used_by":[n for n,r in modules.items() if args.name in r["imports"]]},indent=2))
    elif args.command == "unpack":
        verify()
        install(args.assets.resolve(), args.cache.resolve())
    else:
        compiled(args.command, args.cache.resolve(), args.lean)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
