"""Replay the finite certificates in main.tex using only exact arithmetic."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


def check(condition, description):
    if not condition:
        raise ValueError(description)


def dot(values, counts):
    return sum(value * count for value, count in zip(values, counts, strict=True))


# Each letter denotes one copy of a class. Agent order is R, R, C, C, C.
CLASSES = "ABCDEFGH"
INVENTORY = (3, 1, 3, 3, 3, 1, 3, 1)
MMS_PARTITIONS = (
    ("AAAB", "CDE", "CDE", "CDE", "FGGGH"),
    ("CCCF", "ADG", "ADG", "ADG", "BEEEH"),
)


@dataclass(frozen=True)
class FiveAgentInstance:
    name: str
    sign: int
    values: tuple
    mms: int
    optimum: int
    witness: tuple


GOODS = FiveAgentInstance(
    "goods", 1,
    ((24, 64, 42, 92, 2, 18, 18, 64), (23, 65, 40, 92, 2, 16, 21, 65)),
    136, 134, ("CD", "FGGGH", "CDE", "AAABE", "CDE"),
)
CHORES = FiveAgentInstance(
    "chores", -1,
    ((96, 223, 151, 353, 7, 72, 72, 223), (84, 224, 147, 350, 21, 70, 77, 224)),
    511, 518, ("CD", "FGGGH", "CD", "AAABEE", "CDE"),
)


def bundle_vectors(partition):
    check(Counter("".join(partition)) == dict(zip(CLASSES, INVENTORY)),
          "bundle strings must partition the inventory")
    return [tuple(bundle.count(c) for c in CLASSES) for bundle in partition]


def threshold_test(scores, target):
    """Return feasibility, score ceiling, and the four cardinalities in the paper."""
    ceiling = dot(tuple(map(max, zip(*scores))), INVENTORY) - 4 * target
    powers = [16 ** k for k in range(len(CLASSES))]
    check(5 * max(INVENTORY) < 16, "five inventory digits must add without carries")
    row, col = [], []
    for bundle in product(*(range(m + 1) for m in INVENTORY)):
        code = dot(powers, bundle)
        for values, choices in zip(scores, (row, col)):
            if target <= dot(values, bundle) <= ceiling:
                choices.append(code)

    row_pairs = {a + b for a in row for b in row}
    col_pairs = {a + b for a in col for b in col}
    full = dot(powers, INVENTORY)
    feasible = any(full - pair - c in col_pairs for pair in row_pairs for c in col)
    return feasible, ceiling, (len(row), len(col), len(row_pairs), len(col_pairs))


def verify_five(instance):
    for values, partition in zip(instance.values, MMS_PARTITIONS):
        check(dot(values, INVENTORY) == 5 * instance.mms, "average")
        for bundle in bundle_vectors(partition):
            check(dot(values, bundle) == instance.mms, "equipartition")

    row, col = instance.values
    witnesses = bundle_vectors(instance.witness)
    signed_scores = [instance.sign * dot(v, b)
                     for v, b in zip((row, row, col, col, col), witnesses, strict=True)]
    target = instance.sign * instance.optimum
    check(min(signed_scores) == target, "attaining allocation")
    scores = [tuple(instance.sign * v for v in values) for values in instance.values]
    check(threshold_test(scores, target)[0], "attaining threshold")
    feasible, ceiling, sizes = threshold_test(scores, target + 1)
    check(not feasible, "excluded threshold")
    check(ceiling == (151 if instance.sign == 1 else -428), "certificate interval")
    print(f"A five-agent {instance.name}: MMS {instance.mms}, optimum {instance.optimum}, "
          f"ratio {Fraction(instance.optimum, instance.mms)}")
    print(f"  excluded score {target + 1}: bundle and pair counts {sizes}, intersection empty")


def verify_comparisons():
    # FST, Section 3, at n=5. Reverse the perturbation for the derived chores bound.
    base = (15, 1, 12, 21, 13, 10, 10, 6)
    corrections = ((0, 0, 0, 0, 0, -1, -1, 4), (0, -1, 0, 0, -1, 0, 0, 4))
    for sign in (1, -1):
        values = [tuple(5 * w + sign * d for w, d in zip(base, corr))
                  for corr in corrections]
        for profile, partition in zip(values, MMS_PARTITIONS):
            check(min(profile) >= 0, "nonnegative comparison instance")
            check(all(dot(profile, b) == 230 for b in bundle_vectors(partition)), "FST share")
        scores = [tuple(sign * v for v in row) for row in values]
        check(not threshold_test(scores, sign * 230)[0], "FST obstruction")
    check(Fraction(1, 68) / Fraction(1, 230) == Fraction(115, 34), "goods comparison")
    check(Fraction(1, 73) / Fraction(1, 230) == Fraction(230, 73), "chores comparison")


@dataclass(frozen=True)
class ItemClass:
    count: int
    weight: int
    deficits: tuple


def remaining_family(agent_type, level):
    """Family 0 consists of A items. Family 1 consists of S and L items."""
    return (1 + agent_type + level) % 2


def level_inventory(heights, continuing, delta, weight, x, target):
    items = {}

    def filler(key, count, base, main_deficit):
        if count:
            deficit = target - main_deficit
            items[key] = ItemClass(count, base, (deficit, deficit))

    for k, height in enumerate(heights):
        for letter, offset, copies in (("A", 3, 3), ("S", 2, 2), ("L", 5, 1)):
            family = int(letter != "A")
            deficits = tuple(max(0, x[k] if family == remaining_family(t, k) else -x[k])
                             for t in (0, 1))
            items[letter, k] = ItemClass(copies * height, 8 * k + offset, deficits)

        r = continuing[k]
        if r:
            main = max(x[k], 0) + 2 * max(-x[k + 1], 0)
            filler(("intermediate", k), 3 * r, weight - 9 - 8 * (3 * k + 2), main)
        filler(("bottom", k), height - r, weight - 9 - 24 * k, 3 * max(x[k], 0))

    filler("top", 1, weight - 9, 3 * max(-x[0], 0))
    filler("dummy", delta, weight, 0)
    if delta:
        items["zero"] = ItemClass(3 * delta, 0, (0, 0))
    return items


def level_bundles(t, heights, continuing, delta):
    """Yield bundle multiplicity followed by the four item-class keys."""
    triples = ("AAA", "SSL")
    yield 1, ["top", *((letter, 0) for letter in triples[t])]
    for k, (height, r) in enumerate(zip(heights, continuing)):
        left = remaining_family(t, k)
        if height > r:
            yield height - r, [("bottom", k), *((letter, k) for letter in triples[left])]
        if r:
            patterns = (("SSL", 2), ("LSS", 1)) if left else (("AAA", 3),)
            for (anchor, child1, child2), count in patterns:
                yield r * count, [("intermediate", k), (anchor, k),
                                  (child1, k + 1), (child2, k + 1)]
    if delta:
        yield delta, ["dummy", "zero", "zero", "zero"]


def verify_levels(n):
    """Use multiplicities, so the representation grows only with the depth."""
    check(n >= 1026, "the stated construction starts at 1026")
    b, delta = divmod(n + 2, 4)
    depth = (b - 1).bit_length()
    last = b - 2 ** (depth - 1)
    heights = [2 ** k for k in range(depth)] + [2 * last]
    continuing = heights[:-2] + [last, 0]
    epsilon = Fraction(12, 2 ** depth)
    target, gap, weight = 1 + epsilon, 1 - epsilon, 24 * depth + 17
    x = [Fraction(1, 3)] + [Fraction((-1) ** k, 3) + Fraction(2, 2 ** k)
                             for k in range(1, depth + 1)]
    items = level_inventory(heights, continuing, delta, weight, x, target)
    counts = {key: item.count for key, item in items.items()}
    check(sum(counts.values()) == 4 * n, "item count")
    check(sum(item.weight * item.count for item in items.values()) == n * weight, "base total")
    for item in items.values():
        for deficit in item.deficits:
            check(0 <= deficit <= min(target, 2 * item.weight), "item value and deficit")

    for t in (0, 1):
        used = Counter()
        exclusive = 0
        total = 0
        for count, bundle in level_bundles(t, heights, continuing, delta):
            for key in bundle:
                used[key] += count
            total += count
            check(sum(items[key].weight for key in bundle) == weight, "base bundle")
            deficits = [sum(items[key].deficits[i] for key in bundle) for i in (0, 1)]
            check(deficits[t] == target, "owner bundle")
            if deficits[1 - t] >= target + gap:
                exclusive += count
        check(used == counts and total == n, "complete partition")
        check(exclusive == 2 * b + 2 and exclusive > (n + 1) // 2, "exclusive bundles")

    goods_gap = gap / (2 * weight - target)
    chores_gap = gap / (2 * weight + target)
    check(goods_gap > Fraction(1, 96 * depth + 65), "old goods gap")
    check(chores_gap > Fraction(1, 96 * depth + 71), "old chores gap")
    check(goods_gap >= chores_gap >= Fraction(1, 48 * (depth + 1)), "level bound")
    check(n >= 2 ** (depth + 1) and depth >= 9, "logarithm bound")
    return depth, weight, target, gap


def verify_asymptotic():
    cases = set(range(1026, 1090))
    for depth in (9, 10, 11, 13, 20, 50):
        half = 2 ** (depth - 1)
        for b in (half + 1, half + 2, 3 * half // 2, 2 * half - 1, 2 * half):
            cases.update(4 * b - 2 + delta for delta in range(4))
    for n in sorted(cases):
        verify_levels(n)
    depth, weight, target, gap = verify_levels(1026)
    print(f"A large n: {len(cases)} inventories, both partitions and all deficits checked")
    print(f"A n=1026: ell={depth}, W={weight}, T={target}, loss={gap}, "
          f"goods MMS={2 * weight - target}, chores MMS={2 * weight + target}")
    print("A coefficient: 1/96 -> 1/48 for goods and chores; factor 2")


if __name__ == "__main__":
    verify_five(GOODS)
    verify_five(CHORES)
    verify_comparisons()
    verify_asymptotic()
