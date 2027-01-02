# Exact arithmetic replays

Run with ordinary Python 3 (do not use `python -O`, which disables assertions).
The slice replay requires NumPy for integer arrays; the pinned replay requires
SymPy for exact rational matrices. The symmetry replay uses only the standard
library. No optimizer, remote data, private paths, or downloads are used by
the checkers. Once dependencies are installed, they run offline.

From this directory:

```sh
python verify_slice.py
python verify_symmetry.py
python verify_pinned.py
```

Expected results:

- Slice: `11899/50000` is the excess above one; hence the certified bound is
  `61899/50000 = 1.23798`. Accepted boxes by test:
  2254 (integral), 24, 272, 57, 3 (polygon sizes 6, 12, 24, 48).
  Largest accepted polygon gap: `-3/200000000` (this excludes integral boxes).
- Symmetry: 329 dual vertices and 212 boxes. Largest certified cap displays
  as `1.224993338883493`, strictly below `49/40`. This certifies the
  high-parameter part; the low-parameter part is analytic in the manuscript.
- Pinned example: the level-four dual and scalar contact give `448/3`;
  the level-three primal gives `15128787/100000` for the squared values.

The displayed decimals in checker diagnostics are not used for decisions.
The Python replays verify finite certificates used in the manuscript; they
are not a Lean formalization of the new results.
