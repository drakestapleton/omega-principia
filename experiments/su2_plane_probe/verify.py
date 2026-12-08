"""Controls and holdout. The discovery module never imports this file."""
from fractions import Fraction as Q
from search import Probe, discover, placement, report


def circle_turn(arcs, t):
    """Evaluate the exact angle in turns under arc-length parameterization."""
    if not 0 <= t <= 1 or sum(length for _, length in arcs) != 1:
        raise ValueError("expected one turn")
    elapsed = Q(0)
    for start, length in arcs:
        if t <= elapsed + length:
            return start + (t - elapsed)
        elapsed += length
    raise AssertionError("uncovered parameter")


def main():
    p = discover()
    full = [(Q(0), Q(1))]
    halves = [(Q(0), Q(1, 2)), (Q(1, 2), Q(1, 2))]
    # Constant affine slope 1 on both pieces: endpoints certify the full affine maps.
    for t in (Q(0), Q(1, 2), Q(1)):
        assert circle_turn(full, t) == circle_turn(halves, t) == t
    print("PASS description control: identical affine turn parameter on both pieces")
    assert placement(Probe(Q(2), Q(0), Q(1, 8))) == ("disjoint", "disjoint")
    print("PASS exterior control: both covariances zero")
    shift = (Q(7, 3), Q(-5, 4))
    assert placement(p.translate(*shift), shift) == placement(p) == ("nested", "disjoint")
    print("PASS translation control: identical relative center, radius and heat times")
    assert p == Probe(Q(15, 16), Q(0), Q(3, 64))
    print("Discovered witness:")
    report(p)
    print("Independent benchmark:")
    report(Probe(Q(94, 100), Q(0), Q(2, 100)))


if __name__ == "__main__":
    main()
