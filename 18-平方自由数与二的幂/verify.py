"""Reproduce the small computations in the squarefree-plus-power-of-two note."""

from math import isqrt


def primes_up_to(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            start = prime * prime
            sieve[start::prime] = b"\x00" * ((limit - start) // prime + 1)
    return [number for number in range(2, limit + 1) if sieve[number]]


def order_mod_prime_square(prime: int) -> int:
    modulus = prime * prime
    residue = 2
    order = 1
    while residue != 1:
        residue = 2 * residue % modulus
        order += 1
    return order


def squarefree(number: int) -> bool:
    return number > 0 and all(
        number % (divisor * divisor) != 0
        for divisor in range(2, isqrt(number) + 1)
    )


def main() -> None:
    limit = 1_000_000
    wieferich_primes = [
        prime
        for prime in primes_up_to(limit)
        if prime != 2 and pow(2, prime - 1, prime * prime) == 1
    ]
    assert wieferich_primes == [1093, 3511]
    orders = {
        prime: order_mod_prime_square(prime)
        for prime in [13, *wieferich_primes]
    }
    assert orders == {13: 156, 1093: 364, 3511: 1755}
    assert all(order % 13 == 0 for order in orders.values())

    first_five_powers = [2**exponent for exponent in range(5)]
    for powers in [first_five_powers[1:], first_five_powers]:
        first_miss = next(
            number
            for number in range(3, 850, 2)
            if not any(squarefree(number - power) for power in powers)
        )
        assert first_miss == 849
    square_roots = [2, 11, 13, 29, 7]
    for power, root in zip(first_five_powers, square_roots):
        assert (first_miss - power) % (root * root) == 0
    assert squarefree(first_miss - 32)

    print(f"Wieferich primes through {limit}: {wieferich_primes}")
    print(f"Orders of 2 modulo p^2: {orders}")
    print(f"First odd n > 1 missed by 2, 4, 8, 16 (also by 1): {first_miss}")
    print(f"{first_miss} = 2^5 + {first_miss - 32}")


if __name__ == "__main__":
    main()
