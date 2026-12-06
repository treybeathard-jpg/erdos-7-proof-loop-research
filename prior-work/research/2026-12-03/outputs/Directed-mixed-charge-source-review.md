# Directed mixed-charge source review

**Review d41dbe2e · BACKWARD-CHARGE.** Under the stated independent nested factor model, the compiled backward charge and forward head upper-bound the ideal stage sum for all 64 corners. The computed terminal coefficient also bounds the ideal charge beyond the cutoff at the schedule’s actual distortion of $89/200$. The proof below uses a moment growth coefficient of 13 in Dai–Li–Li–Yi’s Lemma 2.10. The review concerns the source and the independent model. No certificate was executed or replayed.

## Factor law, clipping, and the stage sign

Fix a corner and let $c_p$ be its `cylinder_at_first`. Take independent integer variables $Y_p$ with $\Pr(Y_p\ge1+e)=c_p p^{1-e}$ for $e\ge1$. A coordinatewise quantile coupling gives $X_p\le Y_p$, including when the actual $X_p$ has finite support. The unbounded geometric law has finite first and third moments. Its product dominates the actual earlier product for the increasing hinge and the terminal cubic. [Certificate, factor law and moment updates](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:77>).

Let $U$ be the earlier product of the $Y_p$ and $L$ the earlier product of $K_p=\min(Y_p,10)$. Put $z=1+D\delta$ and $a=1/((1-\delta)D)$. Pointwise,

$$
a(U-z)_+=aU-az+a(z-U)_+\ \le\ aU-az+a(z-L)_+.
$$

The positive correction increases upon replacing $U$ by $L\le U$. The linear and cubic terms use the unbounded product. For instance, $U=11,L=10,z=12$ gives a true hinge of zero and a relaxed numerator $11-12+2=1$. The subtraction uses the total probability one even if some clipped paths leave the state table. [Certificate, forward stage](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:95>), [backward stage](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:243>).

The exact law of $K_p$ has mass $1-c_p$ at 1, mass $c_p(p-1)/p^{k-1}$ at $2\le k<10$, and mass $c_p/p^8$ at 10. The code integerizes these weights exactly. All prime factors of $1,\ldots,10$ lie in $\{2,3,5,7\}$, so the lattice contains every attainable clipped product strictly below the largest stage threshold $H$. Its exponent bound suffices because the numerator of $H$ is at least $H$. The common threshold includes all tail stages and both choices for every head stage. A path at or above $H$ has zero current and future positive corrections since $K_p\ge1$. The unbounded moments continue to account for such paths. [Certificate, lattice and factor law](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:58>), [head thresholds](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:197>).

For $r=1,3$, summation by differences gives

$$
g_r=\mathbb E[Y_p^r]=1+c_p\sum_{e\ge1}((e+1)^r-e^r)p^{1-e}.
$$

Thus $g_1=1+c_pp/(p-1)$. For $r=3$ the summand difference is $3e^2+3e+1$, giving $g_3=1+c_pp(7p^2-2p+1)/(p-1)^3$. Both are the exact moments of the unbounded law. [Certificate, forward moments](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:108>), [backward moments](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:251>).

## Backward invariant and head evaluation

Given current clipped and unbounded products $n,u$, the exact expected relaxed suffix charge is $V(n)+Au+Bu^3-C$. Beyond the last retained prime initialize $V=A=C=0$ and $B$ to `tail_coeff`. Conditioning on the next independent factor and moving backward across stage $p$ gives

$$
\begin{aligned}
V_{\rm new}(n)&=\mathbb E[V(nK_p)]+a(z-n)_+,\\
A_{\rm new}&=Ag_1+a,\\
B_{\rm new}&=Bg_3,\\
C_{\rm new}&=C+az.
\end{aligned}
$$

Take $V=0$ beyond the retained lattice. The code stores, divided by `scale`, entrywise upper bounds for $V$, upper bounds for $A,B$, and a lower bound for $C$. Initialization and every update preserve the invariant. The transition weights and the three positive parts are nonnegative. `v_weights`, `m1_c` and `m3_c` round up, and increments to `const_sub` round down. [Certificate, suffix initialization and recurrence](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:228>).

The head starts at exact unit products. At every stage, `masses/scale` bounds the clipped-state probabilities entrywise from above, and `m1/scale` and `m3/scale` upper-bound the unbounded moments. The nonnegative transitions and upward rounding preserve these bounds. The stage charge computed before each update bounds the relaxed charge because the two positive terms are upper-bounded and the subtraction uses the exact $az$. At the join, the dot product and both moment products preserve the inequality because their multiplier bounds are nonnegative. The join’s ceiling is upward and it subtracts the compiled lower bound. After dividing by `scale`, this bounds the ideal sum at each corner. The separately added overflow allowance is nonnegative. [Certificate, forward rounding](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:86>), [head and suffix join](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:260>).

The three forward comparisons check the ordering of two rounded calculations at those anchors. The invariant proves the comparison with the ideal sum for all corners independently of those checks. [Certificate, anchor checks](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:274>).

## The tail coefficient under the stated schedule

Use the ordinary prime enumeration $p_j$, counting 2 and 3 in the index even though they have no exterior factors. Set $J=\pi(\texttt{limit})$, $b=J-1$, and $\ell=8$. The code asserts $b>(11/4)^8$, which gives $\log b>8$ and forces the cutoff above 3000. At the default cutoff, the rank assertion follows without replaying the sieve. The largest of the 60,001 binomial coefficients in row 60,000 exceeds $2^{59984}$. The factorial valuation formula bounds the valuation of that central coefficient at each prime $p$ by $\lfloor\log_p(60000)\rfloor$, so the coefficient is below $2^{16\pi(60000)}$. Therefore $b\ge3749>(11/4)^8$. [Certificate, rank assertion and coefficient](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:113>), [rank call](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:225>), [Dai–Li–Li–Yi, Lemma 2.10, equation (26)](https://arxiv.org/html/2611.15110v1).

For $p$ beyond the cutoff let $h=\lfloor\log_2 p\rfloor$. The caps $h-1$ and 1 imply $1-s=(h-1+1/(p-1))/p\le h/2^h$ for the survivor fraction $s$. The bit-length assertion and monotonicity of this ratio give $s\ge99/100$. Thus $D=(p-1)s\ge(99/100)(p-1)$, with the same $p-1$ as in the lemma. The schedule uses $\delta=89/200$ and $c_p=1/[p s(1-\delta)]$, so

$$
(p-1)(g_3-1)=\frac{7+12/(p-1)+6/(p-1)^2}{s(111/200)}<13.
$$

Here $p-1\ge3000$ bounds the numerator by $7.01$, while $13(99/100)(111/200)>7.01$. This verifies third-moment growth with $\beta=13$. [Schedule, caps and distortion](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/schedule_and_caps.py:61>), [survivor and denominator](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/schedule_and_caps.py:88>).

The maximum of $(x-z)_+/x^3$ for $x>0$ is $4/(27z^2)$. Using $z\ge D\delta$ and the bound on $D$ shows that the ideal stage charge is bounded by $C_*R_j/(p_j-1)^3$ with $R_j$ the preceding third moment and

$$
C_*=\frac{4}{27\delta^2(1-\delta)}\left(\frac{100}{99}\right)^3.
$$

Lemma 2.10 applies since $\log b\ge\ell>(13-3)/2$. It bounds the tail by $R_{J+1}$ times $C_*/[b^2\ell^2(2\ell-13+3)]=C_*/[6b^2\ell^2]$. The code uses $(32/27)(100/99)^3/[4b^2\ell^2]$, which is larger because $\delta^2(1-\delta)=879231/8000000>1/12$. The code’s displayed prefactor is below the direct per-stage $C_*$ at $89/200$. Its final coefficient is valid because the schedule’s slower third-moment growth improves the denominator enough to compensate. [Certificate, terminal coefficient](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py:119>), [Dai–Li–Li–Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1).
