"""Verify the finite rational certificate for the 112-vertex capacity counterexample."""

from fractions import Fraction
from itertools import product


def quadratic(point):
    a, b, c, d, e, f = point
    return (a * b + c * d + e * e + f * f) % 3


def orthogonal(left, right):
    a, b, c, d, e, f = left
    aa, bb, cc, dd, ee, ff = right
    return (a * bb + b * aa + c * dd + d * cc + 2 * e * ee + 2 * f * ff) % 3 == 0


def verify():
    vertices = [
        point
        for point in product(range(3), repeat=6)
        if next((entry for entry in point if entry), 0) == 1 and quadratic(point) == 0
    ]
    order = len(vertices)
    assert order == 112
    neighbors = [
        {j for j, right in enumerate(vertices) if i != j and orthogonal(left, right)}
        for i, left in enumerate(vertices)
    ]
    assert all(len(row) == 30 for row in neighbors)
    for i in range(order):
        for j in range(order):
            edge = j in neighbors[i]
            assert edge == (i in neighbors[j])
            assert len(neighbors[i] & neighbors[j]) == 20 * (i == j) - 8 * edge + 10

    # J and S are the integer numerators of the constant and -10 projectors.
    s = [[8 * (i == j) - 4 * (j in neighbors[i]) + 1 for j in range(order)]
         for i in range(order)]
    assert all(sum(row) == 0 for row in s)
    assert all(s[i][j] == s[j][i] for i in range(order) for j in range(order))
    for i in range(order):
        for j in range(order):
            assert sum(s[i][k] * s[k][j] for k in range(order)) == 48 * s[i][j]

    constant = Fraction(1, order)
    trace_minus = sum(Fraction(s[i][i], 48) for i in range(order))
    assert trace_minus == 21
    assert all(5 * Fraction(s[i][i], 48) + 7 * constant == 1 for i in range(order))
    for i in range(order):
        for j in range(order):
            identity = int(i == j)
            edge = int(j in neighbors[i])
            minus = Fraction(s[i][j], 48)
            assert 6 * minus - 14 * constant == identity - Fraction(edge, 2)
            assert 28 * constant + 4 * minus == identity + Fraction(1 - identity - edge, 3)
            assert Fraction(168, 5) * (identity - minus - constant) == (
                28 * identity + Fraction(14, 5) * edge - 1
            )
    upper = Fraction(6, 5) * trace_minus + 2
    assert upper == Fraction(136, 5) < 28
    print(f"Verified GQ(3,9): 112 vertices, trace bound {upper}, Lovasz number 28.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python's -O flag to enable exact assertions")
    verify()
