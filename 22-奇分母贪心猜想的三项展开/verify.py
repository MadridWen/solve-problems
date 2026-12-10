"""Exact three-step densities and an independent bounded check, Python 3."""

from fractions import Fraction
from math import gcd


def square_divisibility_modulus(r, s):
    """Smallest h such that s divides r*y**2 exactly when h divides y."""
    rest = s // gcd(r, s)
    h = 1
    p = 3  # s is odd
    while p * p <= rest:
        exponent = 0
        while rest % p == 0:
            rest //= p
            exponent += 1
        h *= p ** ((exponent + 1) // 2)
        p += 2
    return h * rest


def branches(a):
    for r in range(2, 2 * a, 2):
        if gcd(a, r) != 1:
            continue
        for s in range(1, 2 * r, 2):
            h = square_divisibility_modulus(r, s)
            modulus = 2 * r * h
            roots = {
                x for x in range(1, modulus, 2)
                if (a * x * x - r * x + s - r * h) % modulus == 0
            }
            if roots:
                yield r, modulus, roots


def conditional_density(a, classes):
    phi = sum(gcd(i, a) == 1 for i in range(1, a + 1))
    return 2 * sum(Fraction(len(roots), modulus)
                   for _, modulus, roots in classes) / phi


def has_three_terms(a, b):
    """Independent direct rational algorithm, allowing at most three steps."""
    remainder = Fraction(a, b)
    for step in range(1, 4):
        x = -(-remainder.denominator // remainder.numerator)
        if x % 2 == 0:
            x += 1
        remainder -= Fraction(1, x)
        if not remainder:
            return step == 3
    return False


def verify():
    count = 0
    for a in range(3, 32, 2):
        classes = list(branches(a))
        by_r = {}
        for r, modulus, roots in classes:
            by_r.setdefault(r, []).append((modulus, roots))
        density = conditional_density(a, classes)
        print(f"a={a:2}, relative three-term density = {density}")
        for b in range(a + 2, 20_002, 2):
            if gcd(a, b) != 1:
                continue
            r = (a - b) % (2 * a)
            x = (b + r) // a
            hits = sum(x % m in roots for m, roots in by_r.get(r, ()))
            if hits != int(has_three_terms(a, b)):
                raise AssertionError((a, b, hits))
            count += 1
    print(f"Direct and residue tests agree on {count} reduced fractions.")


if __name__ == "__main__":
    verify()
