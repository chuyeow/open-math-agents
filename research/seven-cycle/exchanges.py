"""Exhaustive connected conflict-neighborhood search around a specified C7 code."""
import argparse
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path


def conflicts(x, y):
    return all((a-b) % 7 in (0, 1, 6) for a, b in zip(x, y, strict=True))


def replacement(pool, need):
    """Exact independent-set decision in the small pool of available words."""
    if need == 0:
        return []
    if len(pool) < need:
        return None
    for i, w in enumerate(pool[:len(pool) - need + 1]):
        rest = replacement([x for x in pool[i+1:] if not conflicts(w, x)], need-1)
        if rest is not None:
            return [w] + rest
    return None


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def search(code, radius):
    assert len(code) == len(set(code)) == 367
    assert all(len(w) == 5 and all(0 <= x < 7 for x in w) for w in code)
    assert all(not conflicts(a, b) for a, b in combinations(code, 2))
    seed = set(code)
    masks = defaultdict(int)
    for i, w in enumerate(code):
        for z in product(*[[(v-1) % 7, v, (v+1) % 7] for v in w]):
            masks[z] |= 1 << i
    assert len(masks) == 7**5, "There is an outside word with no seed conflict"
    groups = defaultdict(list)
    incident = defaultdict(list)
    layers = [set() for _ in range(radius+1)]
    for z, mask in masks.items():
        if z not in seed and mask.bit_count() <= radius:
            groups[mask].append(z)
    for mask in groups:
        layers[mask.bit_count()].add(mask)
        for bit in bits(mask):
            incident[bit].append(mask)

    for size in range(1, radius+1):
        tested = 0
        for removed in layers[size]:
            pool = []
            subset = removed
            while subset:
                pool.extend(groups.get(subset, ()))
                subset = (subset-1) & removed
            if len(pool) > size:
                tested += 1
                add = replacement(pool, size+1)
                if add is not None:
                    new_code = [w for i,w in enumerate(code) if not (removed >> i & 1)] + add
                    assert len(new_code) == 368 and all(not conflicts(a,b) for a,b in combinations(new_code,2))
                    return new_code
            if size < radius:
                for bit in bits(removed):
                    for mask in incident[bit]:
                        union = removed | mask
                        n = union.bit_count()
                        if size < n <= radius:
                            layers[n].add(union)
        print(f"removed={size} connected_unions={len(layers[size])} pools_with_enough_candidates={tested} improvements=0", flush=True)
        layers[size].clear()
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('radius', type=int, choices=range(1, 11))
    args = parser.parse_args()
    result = search([tuple(map(int, w)) for w in args.seed.read_text().split()], args.radius)
    if result:
        print('368-word witness:', *(''.join(map(str,w)) for w in result))
