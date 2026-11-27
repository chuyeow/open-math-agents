"""Verify the 700-coordinate seven-cycle construction. Python standard library only."""
import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from typing import NamedTuple

LABELS = "BNADOHV"
PERP = {"BO", "BH", "BV", "NA", "ND", "NO", "NH", "NV", "AD", "AH", "DV"}
PERP |= {s[::-1] for s in PERP}
POWERS = [7**i for i in range(5)]


@cache
def neighbours(x):
    assert 0 <= x < 7**5
    digits = [(x // p) % 7 for p in POWERS]
    choices = [[(d - 1) % 7, d, (d + 1) % 7] for d in digits]
    return {sum(a * p for a, p in zip(word, POWERS)) for word in itertools.product(*choices)}


def independent(points):
    return all(neighbours(x) & points == {x} for x in points)


def families(raw):
    main, aux, h, v = (set(raw[key]) for key in ["I0", "X", "PH", "PV"])
    pairs = raw["private_pairs"]
    removed = {r for r, _ in pairs}
    assert len(main) == len(aux) == 367 and len(pairs) == 8
    assert all(independent(s) for s in [main, aux, h, v])
    assert len(set(itertools.chain.from_iterable(pairs))) == 2 * len(pairs)
    assert h.isdisjoint(v) and h | v == set(itertools.chain.from_iterable(pairs))
    for r, q in pairs:
        assert r in main and q not in main and neighbours(q) & main == {r}
        assert (r in h) != (q in h)
    nh = set.union(*(neighbours(x) for x in h))
    nv = set.union(*(neighbours(x) for x in v))
    assert not aux & nh & nv
    f = dict(B=main-removed, N=aux-(nh|nv), A=aux&nv, D=aux&nh, O=removed, H=h, V=v)
    near = {k: set.union(*(neighbours(x) for x in part)) for k, part in f.items()}
    assert all(f[a].isdisjoint(near[b]) for a,b in PERP)
    return f, near


def separated(words, other=None):
    # Each bit indexes a word in the other list. A surviving bit is a conflict.
    same = other is None
    if same:
        other = words
    if not words or not other:
        return
    k = len(words[0])
    assert all(len(w) == k and set(w) <= set(LABELS) for w in [*words, *other])
    masks = [{a:0 for a in LABELS} for _ in range(k)]
    for i,w in enumerate(other):
        for col,b in zip(masks,w):
            col[b] |= 1 << i
    conflict = [{a:sum(col[b] for b in LABELS if a+b not in PERP) for a in LABELS} for col in masks]
    for i,w in enumerate(words):
        live = (1 << len(other)) - 1
        for col,a in zip(conflict,w):
            live &= col[a]
        assert live == (1 << i if same else 0), "unseparated label words"


def automorphism(x, spec):
    (perm, signs), shifts = spec
    assert sorted(perm) == list(range(5)) and len(shifts) == len(signs) == 5
    assert all(s in (-1,1) for s in signs)
    return sum((((x // POWERS[j]) * s + c) % 7) * p for j,s,c,p in zip(perm,signs,shifts,POWERS))


def parity_product(a,b):
    # Bits 0 and 1 record contact with even and odd products of auxiliary classes.
    mask = 0
    for x,y in itertools.product(range(2), repeat=2):
        if a & (1 << x) and b & (1 << y):
            mask |= 1 << (x ^ y)
    return mask


def flags(x,near):
    return int(x in near['N']) + 2 * int(x in near['A'] or x in near['D'])


PARITY = [[parity_product(a,b) for b in range(4)] for a in range(4)]


def box_count(columns):
    counts = {1:1}  # start with even parity only
    for col in columns:
        nxt = Counter()
        for a,n in counts.items():
            for b,m in col.items():
                nxt[PARITY[a][b]] += n*m
        counts = nxt
    return sum(counts.values()), sum(n for a,n in counts.items() if not a&1)


def count_flat(spec,three_block,f,near,added):
    result = {}
    for k in (3,4,5,6,7,9):
        ws = spec['codes'][str(k)]
        witnesses = [p for p in spec['patterns'].values() if p['k']==k]
        if k == 3:
            assert three_block['words'] == ws
            witnesses = [three_block]
        auts = witnesses[0]['auts']
        assert len(auts) == k and all(p['auts']==auts for p in witnesses)
        assert len(ws[0])==k
        separated(ws)
        stats = [{a:Counter(flags(automorphism(x,aut),near) for x in f[a]) for a in LABELS} for aut in auts]
        counts = [box_count([stats[i][a] for i,a in enumerate(w)]) for w in ws]
        result[k] = tuple(map(sum,zip(*counts)))
        assert all(result[k]==(p['j'],p['q']) for p in witnesses)
        if k==7:
            assert len(added)==7
            for part in added:
                assert part and len(part)==len(set(part)) and independent(set(part))
            # The same automorphism is applied to both sides of this test.
            for w in ws:
                assert any(set(part).isdisjoint(near[a]) for part,a in zip(added,w))
            delta = box_count([Counter(flags(automorphism(x,aut),near) for x in part)
                               for part,aut in zip(added,auts)])
            assert delta == (1245184,0)
    return result, delta


def exchange_code(text,f,near):
    blocks = ['BB','ON','HD','VA','NO','DV','AH']
    separated(blocks)
    transform = [([1,3,0,2,4],[-1,1,1,-1,1]),[2,0,0,2,0]]
    transformed = {k:{automorphism(x,transform) for x in s} for k,s in f.items()}
    original = set().union(*(set(itertools.product(transformed[a],transformed[b])) for a,b in blocks))
    changes = {'-':set(), '+':set()}
    for line in text.splitlines():
        items = line.split('#')[0].split()
        if items:
            sign,x,y = items
            pair = int(x),int(y)
            assert pair not in changes[sign]
            changes[sign].add(pair)
    assert changes['-'] <= original and len(changes['-']) == len(changes['+']) == 272
    kept = original - changes['-']
    by_first = defaultdict(set)
    for x,y in kept:
        by_first[x].add(y)
    for x,y in sorted(changes['+']):
        assert all(by_first[a].isdisjoint(neighbours(y)) for a in neighbours(x))
        by_first[x].add(y)
    code = kept | changes['+']
    jq = len(code), sum(not (PARITY[flags(x,near)][flags(y,near)] & 1) for x,y in code)
    assert jq == (134753,27512)
    return jq


class Gadget(NamedTuple):
    dim:int
    main:int
    pairs:int
    o:int
    h:int
    v:int

    def aux(self):
        return self.o+self.h+self.v

    def own_side(self):
        return self.aux(), self.h+self.v

    def flip(self):
        return self._replace(h=self.v,v=self.h)

    def phi(self):
        return dict(zip(LABELS,(self.main-self.pairs,self.o,self.v,self.h,self.pairs,self.pairs,self.pairs)))


class Pattern(NamedTuple):
    left:Gadget
    neutral:tuple
    horizontal:tuple
    vertical:tuple


def combine(p,r):
    l = p.left
    o,h,v = p.neutral
    jh,qh = p.horizontal
    jv,qv = p.vertical
    return Gadget(l.dim+r.dim,
                  (l.main-l.pairs)*(r.main-r.pairs)+l.pairs*r.aux()+l.aux()*r.pairs,
                  l.pairs*r.o+l.o*r.pairs,
                  o*r.o+qh*r.h+qv*r.v,
                  h*r.o+(jv-qv)*r.v,
                  v*r.o+(jh-qh)*r.h)


def pure(l,r):
    return combine(Pattern(l,l[3:],l.own_side(),l.own_side()),r)


def construct(f,jplus,flat,rule,terminal,tuned):
    """Follow the 40-, 80- and 55-coordinate branches of the pinned expression tree."""
    base = Gadget(5,len(f['B'])+len(f['O']),len(f['O']),len(f['N']),len(f['D']),len(f['A']))
    x10 = pure(base.flip(),base)
    x15 = pure(x10,base)
    ten = Pattern(x10,x10[3:],jplus,x10.own_side())

    def fifteen(change):
        neutral = combine(ten._replace(vertical=jplus) if change else ten,base)
        return Pattern(x15,neutral[3:],flat[3],flat[3])

    def nest(p,c,use_own=False):
        # Gao and HetGao on the same ordered pair share the private transversals.
        # The latter auxiliary is therefore a valid neutral codebook for the former.
        left = pure(p.left,c)
        neutral = combine(p,c)
        side = flat[left.dim//5]
        return Pattern(left,neutral[3:],side,left.own_side() if use_own else side)

    def chain(p,factors):
        for c in factors:
            p = nest(p,c)
        return p

    first = chain(fifteen(tuned),[base,base.flip(),base,base.flip()])
    g1 = combine(first,base.flip()).flip()
    inner = combine(chain(fifteen(False),[base]*3),base).flip()
    second = nest(ten,x10.flip(),use_own=tuned)
    second = chain(second,[x10.flip(),x15.flip()])
    g2 = combine(second,inner).flip()
    third = chain(fifteen(False),[base]*4+[x10.flip()])
    g3 = combine(third,x10.flip()).flip()
    dims = [g.dim for g in (g1,g2,g3)]
    assert dims == [40,80,55]
    vs = [g.phi() for g in (g1,g2,g3)]
    node = {label:sum(math.prod(v[a] for v,a in zip(vs,w)) for w in ws) for label,ws in rule.items()}
    return 4*sum(dims), sum(math.prod(node[a] for a in w) for w in terminal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path,help="directory c7 from Inan's pinned repository")
    args = parser.parse_args()
    cert = json.loads(Path(__file__).with_name('certificate.json').read_text())
    for name,digest in cert['sha256'].items():
        assert hashlib.sha256((args.source/name).read_bytes()).hexdigest() == digest, name
    def load(name):
        return json.loads((args.source/name).read_text())
    rule,terminal = cert['combining_rule'],cert['terminal']
    assert set(rule)==set(LABELS) and all(len(w)==3 for ws in rule.values() for w in ws)
    assert all(len(w)==4 for w in terminal)
    for ws in rule.values():
        separated(ws)
    for a,b in PERP:
        separated(rule[a],rule[b])
    separated(terminal)
    f,near = families(load('base_c7.json'))
    jq = exchange_code((args.source/'exchanges.txt').read_text(),f,near)
    flat,delta = count_flat(load('construction.json'),load('family_codes.json')['J15'],f,near,cert['box'])
    assert flat[3] == (49496015,12843063)
    old = tuple(map(int,(args.source/'certificate.txt').read_text().split()))
    assert construct(f,jq,flat,rule,terminal,False) == old, "upstream replay"
    flat[7] = tuple(a+b for a,b in zip(flat[7],delta))
    d,m = construct(f,jq,flat,rule,terminal,True)
    assert d==old[0]==cert['dimension'] and old[1]<m==int(cert['size'])
    digits = int(cert['floor_16'].replace('.',''))
    assert digits**d <= m*10**(16*d) < (digits+1)**d
    print(f'Upstream code size reproduced at dimension {old[0]}.')
    print(f'Additional words in each 35-coordinate side codebook: {delta[0]:,}.')
    print(f'd = {d}\nM = {m}\nM - upstream M = {m-old[1]}')
    print(f'Verified lower bound: {cert["floor_16"]} (rounded down).')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so that all certificate checks are active.")
    main()
