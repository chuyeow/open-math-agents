"""Exhaust the parity-compatible states at the first crossing into 1 through 25."""

from functools import lru_cache
from math import isqrt

FLOOR = 25
CAP = 50
LOW = (1 << (FLOOR + 1)) - 2
UPPER = ((1 << (CAP + 1)) - 2) ^ LOW
ODD = sum(1 << i for i in range(1, CAP + 1, 2))
PRIME = sum(1 << p for p in range(2, 2 * CAP + 1)
            if all(p % d for d in range(2, isqrt(p) + 1)))


@lru_cache(maxsize=262144)
def finishes(tip, unused):
    if not unused:
        return True
    choices = unused & (PRIME >> tip)
    if not choices:
        return False
    pick = choices.bit_length() - 1
    return finishes(pick, unused ^ (1 << pick))


@lru_cache(maxsize=262144)
def predecessors(tip, unused, depth):
    """Return one compatible chain, nearest earlier entry first."""
    if depth == 0:
        return ()
    candidates = UPPER & ~(unused | (1 << tip)) & (PRIME >> tip)
    larger = unused & ~((1 << (tip + 1)) - 1)
    while candidates:
        bit = candidates & -candidates
        candidates ^= bit
        earlier = bit.bit_length() - 1
        if larger & (PRIME >> earlier):
            continue
        rest = predecessors(earlier, unused | (1 << tip), depth - 1)
        if rest is not None:
            return (earlier,) + rest
    return None


def check():
    totals = [0] * 13
    longest = None
    for tip in range(FLOOR + 1, CAP + 1):
        optional = UPPER & ~(1 << tip) & ~(PRIME >> tip)
        subset = optional
        while True:
            unused = LOW | subset
            imbalance = 2 * (unused & ODD).bit_count() - unused.bit_count()
            if imbalance == 1 - tip % 2:
                totals[0] += 1
                if not finishes(tip, unused):
                    totals[1] += 1
                    for depth in range(1, 12):
                        chain = predecessors(tip, unused, depth)
                        if chain is None:
                            break
                        totals[depth + 1] += 1
                        if depth == 10:
                            longest = (tip, [v for v in range(26, 51) if subset >> v & 1], chain)
            if subset == 0:
                break
            subset = (subset - 1) & optional
    return totals, longest


def single_outlier_at_fifty():
    """Check each possible diversion from a lower-only path and its return."""
    lower = (1 << 51) - 2
    even = lower & ~ODD
    successful = []
    for start in range(1, 50, 2):
        tip, unused = start, lower ^ (1 << start)
        all_returns_finish = True
        while True:
            if tip % 2 == 0:
                choices = unused & even
                while choices:
                    bit = choices & -choices
                    choices ^= bit
                    if not finishes(bit.bit_length() - 1, unused ^ bit):
                        all_returns_finish = False
            if not unused:
                break
            choices = unused & (PRIME >> tip)
            if not choices:
                all_returns_finish = False
                break
            tip = choices.bit_length() - 1
            unused ^= 1 << tip
        if all_returns_finish:
            successful.append(start)
    return successful


if __name__ == "__main__":
    counts, witness = check()
    print("States:", counts[0], "incomplete continuations:", counts[1])
    print("Incomplete states with 1 through 11 earlier entries:", counts[2:])
    print("Example with ten earlier entries:", witness)
    assert counts[11:] == [1, 0]
    starts = single_outlier_at_fifty()
    print("Single-outlier entry values at height 50:", starts)
    assert starts == [9, 11] + list(range(17, 50, 2))
