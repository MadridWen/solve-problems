#!/usr/bin/env python3
"""Verify the shortest Horner collisions for all state limits 2 through 24."""

from itertools import product


# First/last state limit, shortest collision length, and forced x^d - 1 factors.
CASES = (
    (2, 2, 3, (1,)),
    (3, 3, 4, (2,)),
    (4, 4, 5, (2,)),
    (5, 6, 7, (4,)),
    (7, 7, 11, (4, 6)),
    (8, 10, 12, (4, 6)),
    (11, 12, 22, (4, 6, 10)),
    (13, 15, 24, (10, 12)),
    (16, 16, 25, (10, 12)),
    (17, 18, 39, (10, 12, 16)),
    (19, 22, 53, (10, 12, 16, 18)),
    (23, 24, 85, (10, 12, 16, 18, 22)),
)


def binomial(degree):
    return [-1] + [0] * (degree - 1) + [1]


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def divide_exact(multiple, divisor):
    """Divide by a monic polynomial, with coefficients in ascending order."""
    remainder = multiple.copy()
    quotient = [0] * (len(multiple) - len(divisor) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = remainder[i + len(divisor) - 1]
        for j, coefficient in enumerate(divisor):
            remainder[i + j] -= quotient[i] * coefficient
    if any(remainder):
        raise ValueError("Polynomial division left a nonzero remainder")
    return quotient


def binomial_lcm(exponents):
    """Multiply the cyclotomic factors whose indices divide an exponent."""
    indices = {
        index for exponent in exponents
        for index in range(1, exponent + 1) if exponent % index == 0
    }
    factors = {}
    result = [1]
    for index in sorted(indices):
        factor = binomial(index)
        for smaller_index, smaller_factor in factors.items():
            if index % smaller_index == 0:
                factor = divide_exact(factor, smaller_factor)
        factors[index] = factor
        result = multiply(result, factor)
    return result


def first_bounded_multiple(divisor, max_degree):
    """Enumerate normalized output prefixes and recover the unique quotients."""
    constant = divisor[0]
    if abs(constant) != 1:
        raise ValueError("Expected a divisor with constant coefficient ±1")
    checked = 0
    for extra_degree in range(max_degree - len(divisor) + 2):
        for tail in product((0, 1, -1), repeat=extra_degree):
            checked += 1
            quotient = []
            for i, target in enumerate((1,) + tail):
                contribution = sum(
                    quotient[j] * divisor[i - j]
                    for j in range(max(0, i - len(divisor) + 1), i)
                )
                quotient.append((target - contribution) * constant)
            if not quotient[-1]:
                continue
            multiple = multiply(divisor, quotient)
            if max(map(abs, multiple)) == 1:
                return multiple, quotient, checked
    raise ValueError(f"No bounded multiple through degree {max_degree}")


def end_state(word, base, modulus, start):
    for bit in word:
        start = (start * base + int(bit)) % modulus
    return start


def verify_witness(last_limit, coefficients):
    u = "".join("1" if c == 1 else "0" for c in reversed(coefficients))
    v = "".join("1" if c == -1 else "0" for c in reversed(coefficients))
    if u == v:
        raise ValueError("Collision witness must contain two distinct words")
    checks = 0
    for modulus in range(2, last_limit + 1):
        for base in range(modulus):
            for start in range(modulus):
                if end_state(u, base, modulus, start) != end_state(
                    v, base, modulus, start
                ):
                    raise ValueError(f"Invalid collision at {(modulus, base, start)}")
                checks += 1
    return u, v, checks


def main():
    prefixes_checked = 0
    transitions_checked = 0
    for first, last, expected_length, exponents in CASES:
        shift = first.bit_length() - 1
        stride = 1 if first == 2 else 2
        if shift != last.bit_length() - 1 or any(e % stride for e in exponents):
            raise ValueError(f"Invalid row for state limits {first}–{last}")

        # For a shorter collision Q = P/x^shift has at most this many slots.
        shorter_slots = expected_length - 1 - shift
        for exponent in exponents:
            prime = exponent + 1
            if prime > first or any(
                prime % divisor == 0 for divisor in range(2, prime)
            ):
                raise ValueError(f"Expected an available prime, got {prime}")
            if shorter_slots <= exponent * (prime - 1):
                continue
            # Modulo 5 only residues 0 and 1 can have five slots here.
            # The x^6 - 1 factor guarantees both parity sums are zero.
            if not (prime == 5 and shorter_slots == 18 and 6 in exponents):
                raise ValueError(f"Integer lifting needs a proof for prime {prime}")

        divisor = binomial_lcm(tuple(e // stride for e in exponents))
        max_degree = (expected_length - 1 - shift) // stride
        multiple, quotient, checked = first_bounded_multiple(divisor, max_degree)
        length = shift + stride * (len(multiple) - 1) + 1
        if length != expected_length:
            raise ValueError(f"Unexpected collision length at state limit {first}")
        coefficients = [0] * length
        coefficients[shift::stride] = multiple
        u, v, comparisons = verify_witness(last, coefficients)
        prefixes_checked += checked
        transitions_checked += comparisons
        states = str(first) if first == last else f"{first}–{last}"
        print(f"M={states}: first collision at n={length}, quotient={quotient}")
        print(f"  u={u}\n  v={v}")
    print(f"Checked {prefixes_checked} quotient prefixes and "
          f"{transitions_checked} (modulus, base, start) comparisons.")


if __name__ == "__main__":
    main()
