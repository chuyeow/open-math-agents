"""Find exact common greedy suffixes using a bounded window below the larger start."""
from argparse import ArgumentParser
from math import isqrt


def prime_table(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes(len(prime[p * p::p]))
    return prime


def splice(n, width, prime):
    # Bit d stands for n-d. Lower numbers can never outrank a feasible move in the window.
    width = min(width, n - 1)
    full = (1 << (width + 1)) - 1
    sums = sum(1 << d for d in range(2*width + 1) if prime[2*n-d])

    def walk(start):
        d = start
        left = full ^ ((1 << (start + 1)) - 1)
        while True:
            yield d, left
            options = (sums >> d) & left
            if not options:
                return
            pick = options & -options
            d = pick.bit_length() - 1
            left ^= pick

    large = list(walk(0))
    lookup = {state: j for j, state in enumerate(large)}
    best = None
    for delta in range(1, len(large)):
        if best and delta > best[0]:
            break
        for t, pos in enumerate(walk(delta)):
            j = lookup.get(pos)
            if j is not None:
                record = (j, delta, t, pos[0], pos[1])
                if best is None or record[:2] < best[:2]:
                    best = record
                break
    if best is None:
        return None
    j, delta, t, d, left = best
    return dict(m=n-delta, moves=j, common=n-d, larger=[n-x for x, _ in large[:j+1]],
                smaller=[n-x for x, _ in list(walk(delta))[:t+1]],
                upper_holes=[n-e for e in range(d) if left & (1 << e)])


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('start', type=int, nargs='+')
    cli.add_argument('--width', type=int, default=128)
    args = cli.parse_args()
    table = prime_table(2 * max(args.start))
    for n in args.start:
        print(n, splice(n, args.width, table))
