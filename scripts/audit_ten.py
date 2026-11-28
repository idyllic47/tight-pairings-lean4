"""Compare the independent Tutte rectangle test against the dense matching table."""
from math import factorial

from numba import njit

from dense_graph import asc_table, unrank
from verify import rectangle_score


@njit
def compare(n, table, stride):
    bad = 0
    size = len(table)
    for k in range(0, size, stride):
        p = unrank(k, n)
        asc = rectangle_score(p) == n
        desc = rectangle_score(n-1-p) == n
        assert asc == bool(table[k])
        assert desc == bool(table[size-1-k])
        bad += not (asc or desc)
    return bad


if __name__ == "__main__":
    table = asc_table(10)
    assert len(table) == factorial(10)
    bad = compare(10, table, 1)
    assert bad == 132764
    print("checked both directions on all", len(table), "ten-point patterns,", bad, "bad")
