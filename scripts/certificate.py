"""Exact arithmetic cross-check of the printed tables. No external packages.

The inputs are the data printed in paper/proof.tex and the Lean definitions.
This check is independent of Lean's integer encoding. It does not establish
the stochastic reduction or a bound from finite samples of a trajectory.
"""
from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def require(test, detail):
    if not test:
        raise ValueError(detail)


def tables():
    tex = (ROOT / "paper/proof.tex").read_text(encoding="utf8")
    lean = (ROOT / "CountingBounds/Certificate/Weights.lean").read_text(encoding="utf8")
    weights, = re.findall(r"\\tfrac1\{1000\}\(([0-9,]+)\)", tex)
    actual, = re.findall(r"def weight[^\n]+\n\s*\[([0-9,]+)\]", lean)
    require(weights == actual, "Different kernel weights in the paper and Lean")
    u = [Q(int(k), 1000) for k in weights.split(",")]
    require(len(u) == 11 and u[0] == 0 and min(u[1:]) > 0, "Weight support")
    require(max(u) == Q(1551, 1000), "Potential bound")
    for j in range(11):
        require(max(u[j:]) <= u[j] + Q(2, j + 1), f"Scale switch at j={j}")
    budget = {}
    for name, row in re.findall(r"^ *(\d+|\$\\ge13\$)&([0-9&]+)\\\\", tex, re.M):
        n = 13 if name.startswith("$") else int(name)
        cells = row.split("&")
        require(n not in budget and len(cells) == 9, f"Malformed row n={n}")
        budget[n] = [int(t or 0) for t in cells]
    require(set(budget) == set(range(2, 14)), "Missing budget rows")
    budget[0] = budget[1] = [0] * 9
    section = lean.split("def allotment", 1)[1].split("def budget", 1)[0]
    rows = re.findall(r"\| (\d+|_) => \[([0-9,]*)\]", section)
    require([name for name, _ in rows] == [str(n) for n in range(13)] + ["_"],
            "Order of Lean budget rows")
    for n, (_, row) in enumerate(rows):
        values = [int(t) for t in row.split(",") if t]
        require(values + [0] * (9 - len(values)) == budget[n], f"Table mismatch n={n}")
    return u, budget


def coefficients(n, j, u, budget):
    """Return the coefficients of the diagonal remainder in r-1."""
    w = lambda k: u[k] if 0 <= k < len(u) else Q(0)

    def price(k):
        if not 0 <= k < 9:
            return Q(0)
        return Q((n - k) * budget[min(n, 13)][k], 1000)

    if j + 2 <= n and w(j + 2):
        require(price(j) > 0, f"Missing outgoing charge {(n,j)}")
    incoming = Q(0)
    if j >= 2 and w(j):
        square = w(j)**2 * (j-1)*j*(n-j+2)*(n-j+1) / 4
        incoming = square / (4 * price(j-2))

    def remainder(r):
        return (2*r*(r-Q(4, 3)) + (r-Q(1, 3))*(n+2-2*r)
                + (r*r-r*(n+j+2))*w(j) + r*j*w(j-1)
                + ((n-j+1)*(n-j+2)*w(j) + (j+1)*(j+2)*w(j+2))/4
                - price(j) - incoming)

    c = remainder(1)
    a = (remainder(3) - 2*remainder(2) + c)/2
    b = remainder(2) - a - c
    require(a == w(j), f"Leading term {(n,j)}")
    return c, b, 4*a*c-b*b


def positive_coefficients(values):
    # Values of a degree-at-most-two polynomial at n-13 = 0, 1, 2.
    v0, v1, v2 = values
    return min(v0, 4*v1-v2-3*v0, v2-2*v1+v0) >= 0


def verify():
    u, budget = tables()
    small = 0
    for n in range(13):
        for j in range(min(n, 10)+1):
            c, b, margin = coefficients(n, j, u, budget)
            require(c >= 0 and max(b, margin) >= 0, f"Small block {(n,j)}")
            small += 1
    for j in range(11):
        cols = [coefficients(n, j, u, budget) for n in (13, 14, 15)]
        c, b, margin = map(positive_coefficients, zip(*cols))
        require(c and (b or margin), f"Tail j={j}")
    # For j > 10 the certificate reduces to a nonnegative diagonal as in the note.
    require(Q(200,201)**40 <= Q(8199,10000), "Contraction")
    t, g = Q(23,10), Q(1,3)*Q(41,50)**13
    require(g <= Q(3,100), "Starting scale")
    spent = Q(5,12) + t-1 - Q(5,9)*(Q(1,3)-g)
    defect = 4*t/3 - spent + Q(70,9)*g + Q(1551,2000)
    require(defect <= Q(499,200), "Finite-time allowance")
    print(f"Certificate OK: {small} finite rows, 11 tail columns, allowance <= 499/200.")


if __name__ == "__main__":
    verify()
