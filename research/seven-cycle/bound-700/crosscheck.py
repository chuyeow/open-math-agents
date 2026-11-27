"""Replay Inan's independent checker and apply the modifications to its expression tree."""
import itertools
import json
import math
import runpy
import sys
from pathlib import Path


def check(root):
    upstream = runpy.run_path(str(root / "independent_check" / "check_c7.py"))
    cert = json.loads(Path(__file__).with_name("certificate.json").read_text())
    assert upstream["M6"] == upstream["Mclaim"] and upstream["d6"] == 700
    spec = upstream["SPEC"]
    added = cert["box"]
    for part in added:
        assert upstream["indep"](upstream["mask"](part))
    for word in spec["codes"]["7"]:
        assert any(not any(upstream["NR5"][label][x] for x in part)
                   for part, label in zip(added, word))

    def count_added(automorphisms):
        states = []
        for part, aut in zip(added, automorphisms):
            mapping = upstream["autmap"](aut)
            states.append([int(upstream["STATE"][mapping[x]]) for x in part])
        outside = 0
        for columns in itertools.product(*states):
            parity = 1
            for col in columns:
                parity = upstream["SS"][parity][col]
            outside += (parity & 1) == 0
        return math.prod(map(len, added)), outside

    seven = [p for p in spec["patterns"].values() if p["k"] == 7]
    assert all(p["auts"] == seven[0]["auts"] for p in seven)
    extra_j, extra_q = count_added(seven[0]["auts"])
    assert (extra_j, extra_q) == (1245184, 0)

    def subtree(slot):
        gadgets, patterns, pat_dims, gad_dims = upstream["build"]("exchanges.txt")
        if slot == 0:
            left, neutral, plus, _ = patterns["P10A"]
            aux = upstream["phet"](left, gadgets["G5"], neutral, plus, plus)
            left15, _, h, v = patterns["P15A8"]
            patterns["P15A8"] = (left15, aux[2:], h, v)

        def pattern(name):
            if name in patterns:
                return patterns[name], pat_dims[name]
            assert name.startswith("N<") and name.endswith(">")
            inner, right = upstream["split_top"](name[2:-1])
            p, pd = pattern(inner)
            c, cd = gadget(right)
            left = upstream["pgao"](p[0], c)
            aux = upstream["phet"](p[0], c, *p[1:])
            dim = pd + cd
            assert dim == spec["patterns"][name]["k"]
            j, q = upstream["JQ"][name]
            if dim == 7:
                j, q = j + extra_j, q + extra_q
            vertical = ((left[2], left[2] - left[3]) if
                        slot == 1 and name == "N<P10A,sG10A>" else (j, q))
            return (left, aux[2:], (j, q), vertical), dim

        def gadget(name):
            if name in gadgets:
                return gadgets[name], gad_dims[name]
            if name.startswith("s(") and name.endswith(")"):
                p, dim = gadget(name[2:-1])
                return upstream["psig"](p), dim
            assert name.startswith("H[") and name.endswith(")")
            p_name, r_name = name[2:-1].split("](", 1)
            p, pd = pattern(p_name)
            right, rd = gadget(r_name)
            return upstream["phet"](p[0], right, *p[1:]), pd + rd

        return gadget(spec["slots"][slot])

    subtrees = [subtree(i) for i in range(3)]
    top = upstream["rule"](upstream["TAB"]["S3b"], [upstream["Phi"](p) for p, _ in subtrees])
    m = upstream["code"](upstream["CODE"]["K4a"], [top] * 4)
    assert 20 * sum(d for _, d in subtrees) == cert["dimension"]
    assert m == int(cert["size"]) > upstream["M6"]
    print("All 360 digits agree. Direct enumeration of the added box gives", extra_j, extra_q)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check(Path(sys.argv[1]).resolve())
