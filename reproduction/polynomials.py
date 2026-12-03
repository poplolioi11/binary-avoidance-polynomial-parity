"""Exact polynomial arithmetic and signed prefix automata."""

from fractions import Fraction
from itertools import islice
from math import gcd, lcm


def trim(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def polynomial_gcd(first, second):
    left = list(map(Fraction, first))
    right = list(map(Fraction, second))
    while any(right):
        while len(left) >= len(right) and any(left):
            shift = len(left) - len(right)
            factor = left[-1] / right[-1]
            for j, coefficient in enumerate(right):
                left[shift + j] -= factor * coefficient
            trim(left)
        left, right = right, left
    scale = lcm(*(coefficient.denominator for coefficient in left))
    integral = [int(coefficient * scale) for coefficient in left]
    content = gcd(*integral)
    if integral[0] < 0:
        content = -content
    return [coefficient // content for coefficient in integral]


def signed_prefix_automaton(words):
    states = sorted({w[:i] for w in words for i in range(len(w))}, key=lambda w: (len(w), w))
    transitions = []
    for word in states:
        row = []
        for bit in "01":
            appended = word + bit
            if any(appended.endswith(forbidden) for forbidden in words):
                row.append(None)
            else:
                row.append(max(i for i, suffix in enumerate(states) if appended.endswith(suffix)))
        transitions.append(row)

    signed_counts = [1] + [0] * (len(states) - 1)
    while True:
        yield sum(signed_counts)
        next_counts = [0] * len(states)
        for count, (zero, one) in zip(signed_counts, transitions):
            if zero is not None:
                next_counts[zero] += count
            if one is not None:
                next_counts[one] -= count
        signed_counts = next_counts


def certify_fraction(words, numerator, denominator):
    # The automaton fraction has degrees at most the number of states, which
    # is less than the sum of the word lengths. Cross multiplication therefore
    # cannot have the following number of initial zero coefficients by chance.
    bound = sum(map(len, words)) + max(len(numerator), len(denominator))
    terms = list(islice(signed_prefix_automaton(words), bound))
    for n in range(bound):
        observed = sum(coefficient * terms[n - j] for j, coefficient in enumerate(denominator) if j <= n)
        expected = numerator[n] if n < len(numerator) else 0
        if observed != expected:
            raise ValueError(f"Correlation/automaton disagreement for {words} at {n}.")


def mul(left, right):
    value = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            value[i + j] += a * b
    return trim(value)


def sub(left, right):
    value = [0] * max(len(left), len(right))
    for i, a in enumerate(left):
        value[i] = a
    for j, b in enumerate(right):
        value[j] -= b
    return trim(value)


def binomial(degree):
    return [1] + [0] * (degree - 1) + [-1]
