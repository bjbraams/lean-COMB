# Checks of YoungDiagram.rect (6.3): cells (i, j) with i < d, j < m; row index first.
def rect(d, m): return {(i, j) for i in range(d) for j in range(m)}
def rowlens(c):
    rows = {}
    for i, j in c: rows[i] = rows.get(i, 0) + 1
    return [rows[i] for i in sorted(rows)]
for d in range(5):
    for m in range(5):
        assert len(rect(d, m)) == d * m
print("card rect d m = d*m for d, m <= 4: True")
print("rect 0 3 empty:", rect(0, 3) == set(), "; rect 3 0 empty:", rect(3, 0) == set())
print("row lengths rect 2 3:", rowlens(rect(2, 3)), "; rect 3 2:", rowlens(rect(3, 2)))
closed = {(i, j) for i in range(2 + 1) for j in range(3 + 1)}
print("negative control, closed bounds i <= 2, j <= 3:", len(closed), "cells vs", len(rect(2, 3)))
