# Ternary retention follow-up

For each cofactor d of a family with distinct numerical moduli, let N(t) be the number of distinct projected phases with outer cofactor d on live fibre t. Let A_k(t) count original active rows with cofactor d and ternary level at least k. At most one row has any one pair (d,i), so among active rows with cofactor d, at most k have depth below k. Every counted phase comes from an original active row. Thus the physical retention excess (N(t)-k)_+ is bounded by A_k(t).

For the mean bound, sum A_k(t) over the live set T and swap the finite sums over rows and fibres. Each row at level i occurs on at most 3^(h-i) fibres. The depth cap i≤h and injective depth indexing for fixed d bound the total by Σ_{j<h+1-k}3^j. If k≤h+1, the exact geometric identity gives 2 · 3^k · Σ_{j<h+1-k}3^j + 3^k = 3^(h+1). Dropping the nonnegative last term and using 3^h≤2·|T| gives E_T A_k ≤ 3/3^k. If k>h+1 the sum is empty. This establishes the retention inequality on the paper's actual live fibres without an exterior distortion assumption.

For a>0, use (N-(a-1))_+ = 1_{N≥a} + (N-a)_+ to bound q+e by 3·(3/3^a). Establish q≤1 and e≤3/3^a by the corresponding pointwise and tail bounds. Tests include depth 0, k>h and cofactor 1, repeated phases at different levels, and complete-level and absent-level cases.

