"""Check historical SHA-256 digests and prepare temporary fortified replays."""
import argparse
import hashlib
import json
import re
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ROUNDS = (3, 5, 6, 7, 8, 9, 10)


def certificate_hashes():
    hashes = {}
    for row in (ROOT / "CERTIFICATES.sha256").read_text("ascii").splitlines():
        digest, name = row.split("  ", 1)
        hashes[ROOT / name] = digest
    return hashes


def prepare(destination):
    destination.mkdir(parents=True, exist_ok=True)
    audited = certificate_hashes()
    files = sorted(ROOT.glob("round*/certificates/k6_batch*_cert.txt"))
    assert len(files) == 17, len(files)
    assert all(path in audited for path in files), sorted(path.name for path in set(files) - audited.keys())
    for path, expected in sorted(audited.items()):
        data = path.read_bytes()
        lf_data = data.replace(b"\r\n", b"\n")
        observed = hashlib.sha256(lf_data).hexdigest()
        assert observed == expected, (path.name, observed, expected)
        print(expected, path.relative_to(ROOT).as_posix(), "(LF)" if lf_data != data else "(unchanged)")
    manifest = destination / "k6-files.txt"
    manifest.write_text("".join(f"{path.relative_to(ROOT).as_posix()}\n" for path in files), "ascii")
    for round_no in (8, 9, 10):
        original = ROOT / f"round{round_no}"
        snapshot = destination / f"round{round_no}"
        for path in (original / "verification").glob("*.py"):
            target = snapshot / "verification" / path.name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
        for path in (original / "certificates").glob("*"):
            if path.suffix not in (".txt", ".json"):
                continue
            target = snapshot / "certificates" / path.name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))
    for path in files:
        target = destination / path.relative_to(ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))


def fortified_sources(destination):
    """Replay the original coefficient code with check-before-use overflow guards."""
    destination.mkdir(parents=True, exist_ok=True)
    for round_no in ROUNDS:
        source, = (ROOT / f"round{round_no}/verification").glob("*.cpp")
        code = source.read_text("utf-8")
        if round_no == 3:
            code = code.replace("#include <bits/stdc++.h>", "\n".join(
                f"#include <{header}>" for header in
                ("algorithm", "array", "cassert", "chrono", "cstdint", "cstring",
                 "fstream", "functional", "iostream", "limits", "map", "numeric",
                 "set", "string", "unordered_map", "unordered_set", "utility", "vector")
            ))
        else:
            location = re.search(r"static bool replay_tree\([^\n]+?\) \{\n", code)
            assert location, source
            guard = """    // Each target coefficient sums at most 3003 terms of size 1024|P[i]|.
    constexpr i128 split_input_limit = (i128)1 << 104;
    for (const i128 x : P) {
        if (x <= -split_input_limit || x >= split_input_limit) return false;
    }
"""
            code = code[:location.end()] + guard + code[location.end():]
        if round_no == 5:
            marker = "        if (is_latin_cone) {\n"
            assert code.count(marker) == 1
            guard = """            // Certify the face opposite the uniform vertex, where mixed terms vanish.
            for (int k = 1; k < 6; ++k) {
                uint8_t power[6] = {};
                power[k] = 10;
                if (P[IDX10[power[0]][power[1]][power[2]][power[3]][power[4]]] <= 0) return false;
            }
"""
            code = code.replace(marker, marker + guard)
        (destination / f"checked-r{round_no}.cpp").write_text(code, "utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--mode", choices=("hashes", "sources", "both"), default="both")
    args = parser.parse_args()
    if args.mode != "sources":
        prepare(args.output)
    if args.mode != "hashes":
        fortified_sources(args.output)


if __name__ == "__main__":
    main()
