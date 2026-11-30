"""Reproduce the finite checks and the rational enclosure (Python 3, standard library)."""

from fractions import Fraction
from math import isqrt


def primes_up_to(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((limit - p * p) // p + 1)
    return [i for i, is_prime in enumerate(flags) if is_prime]


def totient(n):
    result = n
    factor = 2
    while factor * factor <= n:
        if n % factor == 0:
            result -= result // factor
            while n % factor == 0:
                n //= factor
        factor += 1
    if n > 1:
        result -= result // n
    return result


def direct_classes(m):
    q = 2**m - 1
    divisors = [2**i for i in range(m - 1)]
    pairs = {}
    for s in divisors:
        for t in divisors:
            pairs.setdefault((-4 * s * t) % q, (s, t))
    return pairs


def verify_fraction(p, q, s, t):
    r, remainder = divmod(p + 4 * s * t, q)
    assert remainder == 0 and r > 0
    h = (q + 1) // 4
    a = r * h - s * t
    b = h * p
    c, remainder = divmod(a * b, s * t)
    assert remainder == 0 and min(a, b, c) > 0
    assert 4 * a * b * c == p * (a * b + b * c + c * a)


def finite_check(limit):
    # The least residue at exponent m is at least 2**(m-1) - 1.
    max_m = (limit + 1).bit_length()
    all_classes = [(2**m - 1, direct_classes(m)) for m in range(2, max_m + 1)]
    reduced = [(3, {2}), (15, {7, 11, 13, 14})]
    for ell in primes_up_to(max_m):
        if ell > 2:
            q = 2**ell - 1
            reduced.append((q, {(-2**j) % q for j in range(ell)}))

    primes = primes_up_to(limit)
    missed = []
    for p in primes:
        for q, pairs in all_classes:
            witness = pairs.get(p % q)
            if witness:
                verify_fraction(p, q, *witness)
                covered = True
                break
        else:
            covered = False
            missed.append(p)
        assert covered == any(p % q in residues for q, residues in reduced)

    print(f"p <= {limit}: primes={len(primes)}, covered={len(primes) - len(missed)}, missed={len(missed)}")
    print("first misses:", missed[:10])
    assert missed[0] == 79
    verify_fraction(79, 83, 1, 1)


def density_check():
    cutoff = 31
    upper = Fraction(1, 4)
    for ell in primes_up_to(cutoff):
        if ell > 2:
            upper *= 1 - Fraction(ell, totient(2**ell - 1))
    tail_bound = Fraction(4 * (cutoff + 2), 2**cutoff)
    lower = upper * (1 - tail_bound)
    # Round lower downward and upper upward, using integer arithmetic.
    scale = 10**10
    left = lower * scale
    right = upper * scale
    low_digits = left.numerator // left.denominator
    high_digits = -(-right.numerator // right.denominator)
    print(f"density enclosure: [{low_digits}/{scale}, {high_digits}/{scale}]")


if __name__ == "__main__":
    finite_check(1_000_000)
    density_check()
