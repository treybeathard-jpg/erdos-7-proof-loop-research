# Four bare classes at 17 under the 11 and 13 placement null

Assume a cap-four donor has four bare classes at 17 and that neither 121 nor 169 has two effective classes sharing a live first digit. Then the fixed rolling comparison forces at least three effective classes at 289. An effective pure square is an actual class at modulus 289 whose first digit avoids all bare 17 classes. Arbitrary mixed rows, placements at 17 and higher prime powers remain allowed. This comparison still leaves the three- and four-class cases open.

## Physical cap and reference law

With at most $k$ effective classes modulo 289, the pure 17-axis deletion has Haar mass at most

$$u_k=\frac4{17}+\frac{k}{17^2}+4\sum_{j\ge3}17^{-j}=\frac14-\frac{4-k}{289}.$$

A square inside a bare 17 class adds zero to the union. Overlaps at higher depths can only reduce the union, and the sum retains four available classes at every higher depth. A mixed class does not affect the pure reference cut. On the actual pure survivors, normalized Haar bounds a depth-$e$ cylinder by $17^{-e}/(1-u_k)$. Finite literal rosters at depth four independently check the union with disjoint higher deletions and a square shadowed by a bare class. For the balanced 11 and 13 laws and their exact treatment of deeper shadows, see the [root-balance proof and literal controls](S4-root-balanced-global-clustering.md).

## Fixed-schedule replay

The compared 17 stage uses the new physical cap both in its load and in its nested cylinder tails. Its lower continuation feeds the recalculated baseline at 13. The two scalar pieces also use the changed cylinder law. Thresholds, rounding granularity and the retained late tables are pinned to the same source comparison.

| Law | Directed upper |
| --- | ---: |
| Ordinary saturated control | $2586034510858107796779/2500000000000000000000$ |
| Balanced 11/13, at most two effective 289 | $9992835511670797383033/10^{22}<1$ |
| Balanced 11/13, at most three effective 289 | $10008973680575535634771/10^{22}>1$ |

The numerical conclusion is exact under the stated source comparison. The three-class upper leaves that branch open. [Source comparison](https://arxiv.org/html/2611.15110v1#S3)

## Native receipt

```powershell
python -B -I -X utf8 work/private-root-balance/check-balanced11-13-289.py --output outputs/S4-balanced11-13-289-native.json
```

- Exit code `0` with Python `3.13.17` on Windows.
- [Receipt](S4-balanced11-13-289-native.json), SHA-256 `8a80007ad2f6e9540f57c8b9e6ec2e36abc1d2839cbe1ecd88cce2d68042d875`.
- [Checker](../work/private-root-balance/check-balanced11-13-289.py), SHA-256 `ef2b003db526ec5c19a12274baf40578ee96a86ef776d0ea4b23cefe5192244f`.
