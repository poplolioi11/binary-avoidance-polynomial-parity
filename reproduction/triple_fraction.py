"""Compute the signed correlation fraction for three incomparable words."""

from itertools import permutations

from polynomials import mul, trim


def add(left, right, scale=1):
    value = [0] * max(len(left), len(right))
    for i, coefficient in enumerate(left):
        value[i] += coefficient
    for i, coefficient in enumerate(right):
        value[i] += scale * coefficient
    return trim(value)


def determinant(matrix):
    polynomial = [0]
    for columns in permutations(range(3)):
        inversions = sum(columns[i] > columns[j] for i in range(3) for j in range(i + 1, 3))
        term = [1]
        for row, column in enumerate(columns):
            term = mul(term, matrix[row][column])
        polynomial = add(polynomial, term, (-1) ** inversions)
    return polynomial


def signed_weight(word):
    return (-1) ** word.count("1")


def correlates(first, second):
    coefficients = [0] * len(second)
    for overlap in range(1, min(len(first), len(second)) + 1):
        if first[-overlap:] == second[:overlap]:
            tail = second[overlap:]
            coefficients[len(tail)] += signed_weight(tail)
    return trim(coefficients)


def fraction(words):
    assert len(words) == 3
    assert all(first not in second for i, first in enumerate(words)
               for j, second in enumerate(words) if i != j)
    overlap = [[correlates(first, second) for second in words] for first in words]
    e = [[0] * len(word) + [signed_weight(word)] for word in words]
    modified = [[add(coefficient, e[j]) for j, coefficient in enumerate(row)] for row in overlap]
    return determinant(overlap), determinant(modified)
