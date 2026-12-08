"""Exact Omega distinguishing-continuation search. Coordinates are relative to the outer center."""
from fractions import Fraction as Q
from dataclasses import dataclass


@dataclass(frozen=True)
class Probe:
    x: Q
    y: Q
    r: Q

    def translate(self, dx, dy):
        return Probe(self.x + dx, self.y + dy, self.r)


def placement(p, origin=(0, 0)):
    """Sufficient strict certificates; 'unknown' includes intersecting and tangent cases."""
    x, y, r = p.x - origin[0], p.y - origin[1], p.r
    if r <= 0:
        raise ValueError("a probe must have positive radius")
    d2 = x*x + y*y
    inside = r < 1 and d2 < (1-r)**2
    outside = d2 > (1+r)**2
    edge = max(abs(x), abs(y)) - r
    square_clear = edge > 0 and 4*edge**2 > Q(22, 7)
    circle = "nested" if inside else "disjoint" if outside else "unknown"
    return circle, "disjoint" if square_clear else "unknown"


def discover():
    # Positive x-axis suffices by symmetry. Largest certified radius first,
    # then smallest abscissa. Only probe parameters are enumerated.
    for k in range(63, 0, -1):
        for i in range(65):
            p = Probe(Q(i, 64), Q(0), Q(k, 64))
            if placement(p) == ("nested", "disjoint"):
                return p
    raise RuntimeError("no certified separator in this family")


def report(p):
    assert p.y == 0 and placement(p) == ("nested", "disjoint")
    left, right = p.x-p.r, p.x+p.r
    print(f"center=({p.x},0), radius={p.r}, b=pi*{p.r**2}")
    print(f"triangle bound |z| <= {right} < 1; z.x >= {left} > 0; "
          f"4*({left})^2 = {4*left**2} > 22/7 > pi")
    print("Cov(circle,P)=exp(-3*g^2*(pi-b)/8)*Var(W_P)>0; Cov(square,P)=0")


if __name__ == "__main__":
    report(discover())
