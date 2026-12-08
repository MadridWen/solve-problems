"""Reproduce the bounds and finite computations for Erdős Problem 11."""

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, prod

SPECIAL = (1093, 3511)
SEVEN = (3, 5, 7, 11, 13, *SPECIAL)


def primes_up_to(limit: int) -> list[int]:
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def prime_factors(n: int) -> list[int]:
    factors = []
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            factors.append(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        factors.append(n)
    return factors


def order_from_multiple(modulus: int, multiple: int) -> int:
    assert pow(2, multiple, modulus) == 1
    order = multiple
    factors = prime_factors(multiple)
    for q in factors:
        while order % q == 0 and pow(2, order // q, modulus) == 1:
            order //= q
    assert pow(2, order, modulus) == 1
    assert all(
        pow(2, order // q, modulus) != 1 for q in factors if order % q == 0
    )
    return order


def prime_square_order(p: int) -> int:
    return order_from_multiple(p * p, p * (p - 1))


def capacity_bound(orders: list[int]) -> int:
    """Return the first H where even the sum of maximum hits is below H."""
    weight = sum(Fraction(1, d) for d in orders)
    assert weight < 1
    upper = int(Fraction(len(orders)) / (1 - weight)) + 1
    for h in range(1, upper + 1):
        if sum((h - 1) // d + 1 for d in orders) < h:
            return h
    raise AssertionError("The proved upper bound should exceed the sum of capacities")


def crt(congruences: list[tuple[int, int]]) -> tuple[int, int]:
    """Combine (residue, modulus) pairs with pairwise coprime moduli."""
    a, modulus = 0, 1
    for r, q in congruences:
        k = (r - a) * pow(modulus, -1, q) % q
        a += modulus * k
        modulus *= q
    return a, modulus


def blocker(n: int, exponent: int, primes: tuple[int, ...]) -> int | None:
    return next((p for p in primes if n % (p * p) == pow(2, exponent, p * p)), None)


def projected_crt(n: int, orders: dict[int, int]) -> int:
    projected: dict[int, set[int]] = {}
    for p, d in orders.items():
        q = 13 if p in SPECIAL else p
        assert d % q == 0
        blocked = projected.setdefault(q, set())
        residue = 1
        for e in range(d):
            if residue == n % (p * p):
                blocked.add(e % q)
                break
            residue = 2 * residue % (p * p)
    congruences = [
        (next(r for r in range(1, q + 1) if r % q not in bad), q)
        for q, bad in sorted(projected.items())
    ]
    e, period = crt(congruences)
    return e or period


def scan_odd_numbers(limit: int, primes: list[int]) -> None:
    """Sieve odd squarefree numbers, then find the least exponent for each odd n."""
    squarefree = bytearray(b"\x01") * ((limit + 1) // 2)
    for p in primes:
        if p == 2:
            continue
        if p * p > limit:
            break
        # Index i denotes 2*i+1. Odd multiples of p^2 are p^2 slots apart.
        first = (p * p - 1) // 2
        squarefree[first :: p * p] = bytes((len(squarefree) - 1 - first) // (p * p) + 1)

    histogram = [0] * limit.bit_length()
    records = []
    largest = 0
    powers = [(e, 1 << (e - 1)) for e in range(1, limit.bit_length())]
    for i in range(1, len(squarefree)):
        for e, offset in powers:
            if offset > i:
                raise AssertionError(f"No representation for {2 * i + 1}")
            if squarefree[i - offset]:
                histogram[e] += 1
                if e > largest:
                    records.append((2 * i + 1, e))
                    largest = e
                break
        else:
            raise AssertionError(f"No representation for {2 * i + 1}")
    assert sum(histogram) == len(squarefree) - 1
    print(f"Odd n through {limit:,}: {sum(histogram):,} verified")
    print("Histogram (least positive exponent):", histogram[1 : largest + 1])
    print("Records (n, least positive exponent):", records)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("--limit must be at least 3")

    primes = primes_up_to(max(1 << 14, isqrt(args.limit)))
    orders = {p: prime_square_order(p) for p in primes if 2 < p <= 1 << 14}
    known_orders = {p: orders[p] for p in SEVEN}
    assert list(known_orders.values()) == [6, 20, 21, 110, 156, 364, 1755]
    assert [p for p in orders if pow(2, p - 1, p * p) == 1] == list(SPECIAL)
    for p, d in orders.items():
        little_order = order_from_multiple(p, p - 1)
        assert d == little_order * (1 if p in SPECIAL else p)
    print("Orders for seven primes:", known_orders)

    scale = 10**9
    upper = sum((scale + d - 1) // d for d in orders.values())
    assert upper == 320_609_469
    tail = Fraction(3, 14) * Fraction(4, 128)
    combined = Fraction(upper, scale) + tail
    assert combined < Fraction(1, 3)
    print(f"Dyadic bound: {upper}/{scale} + {tail} = {combined} < 1/3")

    selections = [("seven primes", list(SEVEN))]
    selections += [(f"odd p <= {cap}", [p for p in orders if p <= cap])
                   for cap in (100, 1000, 10_000)]
    for label, chosen in selections:
        moduli = {13 if p in SPECIAL else p for p in chosen}
        crt_product = prod(moduli)
        h = capacity_bound([orders[p] for p in chosen])
        print(f"{label}: k={len(chosen)}, CRT product digits={len(str(crt_product))}, "
              f"short capacity H={h}, linear bound H={(3 * len(chosen) + 1) // 2}")

    assigned = dict(zip(SEVEN, (1, 2, 3, 4, 5, 6, 8), strict=True))
    n, modulus = crt([(1, 2), *((pow(2, e, p * p), p * p) for p, e in assigned.items())])
    if n <= 2**9:
        n += modulus
    blocked = [blocker(n, e, SEVEN) for e in range(1, 9)]
    assert blocked == [3, 5, 7, 11, 13, 1093, 3, 3511]
    assert blocker(n, 9, SEVEN) is None
    e_crt = projected_crt(n, known_orders)
    assert blocker(n, e_crt, SEVEN) is None
    print(f"Seven-prime sharp example: n={n}, step={modulus}, "
          f"blocks={blocked}, first safe e=9, projected CRT e={e_crt}")
    factors = (3, 7, 83, 787043, 4388809955833)
    assert prod(factors) == n - 2**9
    assert len(set(factors)) == len(factors)
    assert all(p % d != 0 for p in factors for d in range(2, isqrt(p) + 1))
    assert e_crt > n.bit_length()
    print("Squarefree factors of n - 2^9:", factors)
    scan_odd_numbers(args.limit, primes)


if __name__ == "__main__":
    main()
