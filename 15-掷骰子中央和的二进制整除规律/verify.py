"""Exact, finite checks for the valuation of the central dice coefficient."""

from itertools import product
from math import comb


def multiply_by_die(coefficients, faces):
    """Multiply by 1 + x + ... + x^(faces-1) using a sliding sum."""
    result = []
    window = 0
    for degree in range(len(coefficients) + faces - 1):
        if degree < len(coefficients):
            window += coefficients[degree]
        if degree >= faces:
            window -= coefficients[degree - faces]
        result.append(window)
    return result


def by_inclusion_exclusion(faces, m):
    """Count bounded compositions of (faces-1)*m into 2*m parts."""
    if m == 0:
        return 1
    total = (faces - 1) * m
    dice = 2 * m
    return sum(
        (-1) ** j * comb(dice, j) * comb(total - faces * j + dice - 1, dice - 1)
        for j in range(total // faces + 1)
    )


def valuation_two(value):
    if value <= 0:
        raise ValueError("valuation_two requires a positive integer")
    return (value & -value).bit_length() - 1


def check_central_terms(faces, largest_m):
    # Start with the empty roll. Keep the full polynomial for each dice count.
    distribution = [1]
    for dice in range(2 * largest_m + 1):
        if dice:
            distribution = multiply_by_die(distribution, faces)
        if dice % 2:
            continue
        m = dice // 2
        degree = (faces - 1) * m
        central = distribution[degree]
        if central != by_inclusion_exclusion(faces, m):
            raise AssertionError(f"coefficient disagreement at L={faces}, m={m}")

        actual = valuation_two(central)
        target = degree.bit_count()
        if faces & (faces - 1) == 0:
            if actual != target:
                raise AssertionError(f"power-of-two case failed at L={faces}, m={m}")
        elif m == 1:
            if central != faces or actual >= target:
                raise AssertionError(f"expected witness at L={faces}, m=1")


def check_small_rolls():
    cases = 0
    for faces in range(1, 7):
        for m in range(4):
            degree = (faces - 1) * m
            count = sum(sum(roll) == degree for roll in product(range(faces), repeat=2 * m))
            if count != by_inclusion_exclusion(faces, m):
                raise AssertionError(f"direct roll count failed at L={faces}, m={m}")
            cases += 1
    return cases


def check_basis(faces):
    # Expand sum_i gamma_i * x^i * (1+x)^(d-2i) and compare every coefficient.
    d = faces - 1
    coefficients = [0] * faces
    for i in range(d // 2 + 1):
        gamma = (-1) ** i * comb(d - i, i)
        for j in range(d - 2 * i + 1):
            coefficients[i + j] += gamma * comb(d - 2 * i, j)
    if coefficients != [1] * faces:
        raise AssertionError(f"basis expansion failed at L={faces}")


def main():
    face_counts = [*range(1, 33), 63, 64, 65, 127, 128, 129]
    largest_m = 36
    for faces in face_counts:
        check_central_terms(faces, largest_m)
        check_basis(faces)
    power_count = sum((faces & (faces - 1)) == 0 for faces in face_counts)
    print(f"Independent central coefficient comparisons: {len(face_counts) * (largest_m + 1)}")
    print(f"Valuation equalities for power-of-two L: {power_count * (largest_m + 1)}")
    print(f"Non-power-of-two witnesses at m=1: {len(face_counts) - power_count}")
    print(f"Polynomial basis expansions: {len(face_counts)}")
    print(f"Direct roll enumerations: {check_small_rolls()}")


if __name__ == "__main__":
    main()
