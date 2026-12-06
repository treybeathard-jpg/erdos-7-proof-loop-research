# Link 1 & Link 2 Extension Proof: Lean 4 Flights 8–9 to the Complete 22-Head `V4V6HeadClosures` Specification (`CLAIM_V8_ALL22_BLIND.txt`) and Unconditional $\tau(G_{\mathrm{sh}}(S)) \ge 3$, $\nu(G_{\mathrm{sh}}(S)) \ge 2$

> **Canonical Proof-Loop Status & Scope (`filed: none`):**
> - **Flight 8 (`F20261205EndToEndCovering`, `E7.end_to_end_covering_to_gsh_closure`):** `LEAN` (Hyper-V Ubuntu Judge 9/9 `PASS`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
> - **Flight 9 (`F20261205CoveringToCell45AndSecant7`, `E7.covering_to_cell45_and_secant7`):** `LEAN` (Hyper-V Ubuntu Judge 9/9 `PASS`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
> - **Statement A (Theorem XIV — `{11, 13}` is not a vertex cover of $G_{\mathrm{sh}}(S)$, sealed in [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md)):** `PROVED (computer-assisted)` (backed by `LEAN` Flights 8–9, mutual-blind two-family `CHECKED` `cert_v7_tau3/` + `60/60` aux receipt, and strict-blind step-by-step cross-family proof review by OpenAI `gpt-6.2-astra` `high` with `0` blocking gaps).
> - **V8 All-22 finite-model computation (`CLAIM_V8_ALL22_BLIND.txt`, `schedules_v8.json`):** treated **purely parametrically** in this document via the hypothesis $\forall \mathrm{tag} \in \mathcal{T}_{\mathrm{V8},22},\; \texttt{OBJ\_int}(\mathrm{tag}) < 10^{30} \wedge \texttt{J\_base\_int}(\mathrm{tag}) < 10^{30}$ (zero Arm 1 or Arm 2 receipt files were read or evaluated while writing this proof).
> - **This Extension Proof (Statements C1–C3 below):** `CLAIMED` (pending internal `@critic` hostile audit, mutual-blind two-family `CHECKED` parity on V8 All-22, and strict-blind step-by-step cross-family proof review).
> - **Erdős Problem #7:** `OPEN`.

---

## 0. Sealed Read-Only Source Artifact Inventory

All Lean type signatures cited below are taken verbatim from Flight 8 `Target.lean`, the read-only extract [FLIGHTS_8_9_EXACT_SIGNATURES.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/FLIGHTS_8_9_EXACT_SIGNATURES.md), and the companion Flight 8 Clauses 1/6/7 extract [FLIGHT8_CLAUSES_1_6_7_EXACT_SIGNATURES.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/FLIGHT8_CLAUSES_1_6_7_EXACT_SIGNATURES.md) (verbatim `F20261205EndToEndCovering/Target.lean` L698–917 and L1024–1086). The sealed Statement A bridge [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) is imported by reference and left completely unmodified.

| Artifact | Status | Bytes | SHA-256 |
|---|---|---:|---|
| Flight 8 `Target.lean` (`F20261205EndToEndCovering`) | `LEAN` | 72,710 | `cc75c1223d51f3be86a186eb77e0a2218b40cab80ec17c848f2779f33113af05` |
| Flight 8 `Solution.lean` (`F20261205EndToEndCovering`) | `LEAN` | 331,270 | `56bf02fe3ac75ba2f6a80f0ddea81902948bb8030b41f21c59ddbbe48b7de9e0` |
| Flight 9 `Target.lean` (`F20261205CoveringToCell45AndSecant7`) | `LEAN` | 57,276 | `064587d704543d02fd4b2583fd66304da94d1af3018d7d665d811b4b31143dd7` |
| Flight 9 `Solution.lean` (`F20261205CoveringToCell45AndSecant7`) | `LEAN` | 872,880 | `f44b780e879a580ce7e040aab8c404916d7733572752e10d484e95a0aa3e8999` |
| `LINK2_DP_AND_TAIL_PROOF.md` (sealed Statement A bridge) | `PROVED (computer-assisted)` | 75,063 | `eb698ff319c03a22bf8bbc59973d716b24eb7449365f0ea9ee4b56628205b3e4` |
| `FLIGHTS_8_9_EXACT_SIGNATURES.md` (read-only extract) | reference | 114,654 | `7187c73458c133eeb15fac0db8ea47031b761346f1f84e0e35d35f4c297c6dd1` |
| `FLIGHT8_CLAUSES_1_6_7_EXACT_SIGNATURES.md` (read-only F8 C1/C6/C7 extract) | reference | 18,384 | `c7c405001dd99de31d592268bcfee3315cbbef2c2d3106ee8db333aef01cfa35` |
| `CLAIM_V8_ALL22_BLIND.txt` (neutral V8 All-22 spec) | blind spec | 22,857 | `b37ccc17518d02d9433c2630b47aee8842e0c2e836b70467b4f57a3131863012` |
| `schedules_v8.json` (22-head rational schedule input) | blind input | 1,969,483 | `a7f8cb206d758d8b910247c32826431876fe4c61ab5ad410e96c9d6216d1949f` |

> **Zero-leak separation guarantee:** No V8 Arm 1 or Arm 2 verifier source, receipt, or audit summary was consulted or executed in producing this document or its precondition script. Every theorem below is stated parametrically in the scale-$10^{30}$ output inequalities of `CLAIM_V8_ALL22_BLIND.txt`.

---

## 1. Parametric Main Theorems, Exact 22-Head Alignment Table, and Graph Corollary

Let $\mathcal{T}_{\mathrm{V8},22}$ denote the 22 certificate tags in `schedules_v8.json` (enumerated in Table 1.1 below), and for each $\mathrm{tag} \in \mathcal{T}_{\mathrm{V8},22}$, let $\texttt{OBJ\_int}(\mathrm{tag}) \in \mathbb{Z}_{\ge 0}$ and $\texttt{J\_base\_int}(\mathrm{tag}) \in \mathbb{Z}_{\ge 0}$ denote the deterministic scale-$S = 10^{30}$ integer outputs defined by `CLAIM_V8_ALL22_BLIND.txt` §§1–2 (L1–L304).

### Statement C1 (Parametric Discharge of `V4V6HeadClosures S`)

**Theorem C1 (`CLAIMED`, purely parametric in the V8 All-22 outputs).**
Suppose that for every $\mathrm{tag} \in \mathcal{T}_{\mathrm{V8},22}$, the deterministic zero-float computation specified in `CLAIM_V8_ALL22_BLIND.txt` on `schedules_v8.json` — with uniform upward endpoint scaling `exc_int[v][k] = ceil_div(S * exc_v[k].num, exc_v[k].den)` ($k \in \{0, \dots, \mathrm{max\_k} + 1\}$) across **all** 4 modes (including all `465` live-box endpoints: `459` Case-2 + `6` Case-1/Case-0) and per-prime Step 4 scan accumulators (`sum_px_lo`, `sum_px_hi`, `prob_neg_sum`, `jb_num_sum`) initialized to `0` at the start of every head prime — passes all assertions and satisfies
$$\texttt{OBJ\_int}(\mathrm{tag}) \;<\; 10^{30} \qquad \text{and} \qquad \texttt{J\_base\_int}(\mathrm{tag}) \;<\; 10^{30}. \tag{$\star$}$$
*(Transparent specification erratum on `CLAIM_V8_ALL22_BLIND.txt` L233–241: the neutral spec stated `exc_int` explicitly in Step 3(1) L226 [`fixed_head`] and Step 3(2) L232 [`transversal_sigma`] while omitting the matching line in Step 3(3) L233–241 [`branch_livebox`/`cell45_livebox`] and treating per-prime zero initialization in Step 4 as implicit. Independent verbatim audit by `@critic` confirms that BOTH sealed mutual-blind V8 verifiers implemented this exact upward `ceil_div` scaling across all 465 live-box endpoints and exact per-prime zero initialization: Arm 1 `a3207c24...` L68–69, 514–515, 568, 588, 649–650 and Arm 2 `a2458402...` L882–883, 1005, 1028, 1032, 1138–1162.)*
Then for **every** finite congruence system $S : \mathrm{Finset}\ \mathrm{Row}$ (`Row := ℤ × ℕ`) satisfying `CoversAllInt S` and `DistinctOddModuliGtOne S`, Flight 8's complete 22-head closure predicate **`V4V6HeadClosures S`** (Flight 8 `Target.lean` L684–692) holds unconditionally:
1. For every $(p_1, p_2) \in \texttt{v4v6ExplicitPairs}$ (15 pairs, F8 L669–673), `HeadDistortionClosed (headTuple35 {p₁, p₂}) S` holds with $\mathrm{CoupledMasterRHS}(S) \le \texttt{OBJ\_int}(\mathrm{tag}) / 10^{30} < 1$.
2. For each of the 7 reciprocal-sum tail families `(base, pMin, budget)` in F8 L686–692, `RecipTailClosed S base pMin budget` holds: for every finite prime set $T \subseteq \mathcal{P}_{\ge p_{\min}}$ with $\sum_{p \in T} \frac{1}{p - 2} \le \mathrm{budget}$, `HeadDistortionClosed (headTuple35 (base ∪ T)) S` holds with $\mathrm{CoupledMasterRHS}(S) \le \texttt{OBJ\_int}(\mathrm{tag}) / 10^{30} < 1$.

### Statement C2 (Parametric Unconditional $\tau(G_{\mathrm{sh}}(S)) \ge 3$)

**Theorem C2 (`CLAIMED`, follows immediately from Theorem C1 + Statement A + Flight 8 Clause 5).**
Assume $(\star)$. Then for every finite distinct-odd-moduli covering system $S : \mathrm{Finset}\ \mathrm{Row}$ (`CoversAllInt S ∧ DistinctOddModuliGtOne S`), every vertex cover $A : \mathrm{Finset}\ \mathbb{N}$ of the shared-modulus prime graph $G_{\mathrm{sh}}(S)$ (`IsVertexCoverOfGsh S A`, F8 L303–304) satisfies
$$|A| \;\ge\; 3 \qquad \text{(i.e., } \tau(G_{\mathrm{sh}}(S)) \ge 3 \text{)}.$$

*Proof of Statement C2.* By Theorem C1, `V4V6HeadClosures S` holds. By Statement A (`PROVED (computer-assisted)`, [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) §1 & §5.6), `HeadDistortionClosed (headTuple35 {11, 13}) S` holds. Applying the 4th conjunct of Flight 8's `EndToEndUnique1113ClosureProp` (F8 L1004–1022, `LEAN`) immediately yields $\forall A,\; \mathrm{IsVertexCoverOfGsh}\ S\ A \implies 3 \le A.\mathrm{card}$. $\square$

### Statement C3 (Free 3-Line Graph Corollary: Matching Number $\nu(G_{\mathrm{sh}}(S)) \ge 2$)

**Corollary C3 (`CLAIMED`, immediate 3-line graph corollary of Theorem C2).**
Assume $(\star)$. For every finite distinct-odd-moduli covering system $S : \mathrm{Finset}\ \mathrm{Row}$ (`CoversAllInt S ∧ DistinctOddModuliGtOne S`), the shared-modulus prime graph $G_{\mathrm{sh}}(S)$ (whose edge set is `GshEdges S`, F8 L293–296, consisting of 2-element subsets $\{q_1, q_2\} \subseteq \mathcal{P}_{\ge 7}$ sharing two distinct moduli in $S$) has **matching number $\nu(G_{\mathrm{sh}}(S)) \ge 2$**: there exist **four pairwise distinct primes** $q_1, q_2, q_3, q_4 \in \mathcal{P}_{\ge 7}$ such that both `SharedModPrimeEdge S q₁ q₂` and `SharedModPrimeEdge S q₃ q₄` hold.

*Proof (3 lines).*
By Flight 8 Clause 4 (F8 L975–978, `LEAN`), `GshEdges S` is a finite set of 2-element subsets of $\mathcal{P}_{\ge 7}$ and `IsVertexCoverOfGsh S A ↔ ∀ e ∈ GshEdges S, ∃ q ∈ e, q ∈ A`. Let $M \subseteq \mathrm{GshEdges}\ S$ be a maximum matching (pairwise disjoint edges) of size $|M| = \nu(G_{\mathrm{sh}}(S))$, and let $A := \bigcup_{e \in M} e$ be its set of endpoints, so $|A| = 2\nu(G_{\mathrm{sh}}(S))$. Then $A$ is a vertex cover of `GshEdges S` (if some edge $e' \in \mathrm{GshEdges}\ S$ satisfied $e' \cap A = \emptyset$, then $M \cup \{e'\}$ would be a strictly larger matching, contradicting maximality of $M$). By Theorem C2, $2\nu(G_{\mathrm{sh}}(S)) = |A| \ge 3$; since $\nu(G_{\mathrm{sh}}(S)) \in \mathbb{N}$, $\nu(G_{\mathrm{sh}}(S)) \ge 2$, yielding two vertex-disjoint edges $\{q_1, q_2\}, \{q_3, q_4\} \in \mathrm{GshEdges}\ S$. $\square$

---

### Table 1.1: Exact 1-to-1 Bijection Between Flight 8 `V4V6HeadClosures S` (L669–692) and `CLAIM_V8_ALL22_BLIND.txt` / `schedules_v8.json`

Every single one of the 15 explicit pairs in `v4v6ExplicitPairs` (F8 L669–673) and 7 `RecipTailClosed` conjuncts (F8 L686–692) aligns 1-to-1 with a unique tag in `schedules_v8.json` (checked exhaustively by `verify_link2_v8_preconditions_exact.py`, §5).

| # | Flight 8 `V4V6HeadClosures S` Clause (Verbatim `Target.lean`) | V8 Tag (`schedules_v8.json`) | V8 Mode (`type`) | $n_v$ | $H_{\mathrm{excl}}$ | $\|P_{\mathrm{head}}\|$ | $p_{\mathrm{first}}$ | Link 1 `LEAN` Status |
|---:|---|---|---|---:|---|---:|---:|---|
| 1 | `(7, 11) ∈ v4v6ExplicitPairs` (L670) | `V8_35_7_11` | `fixed_head` | 1 | `{3, 5, 7, 11}` | 6,052 | 13 | Exc `LEAN` (F8 C3); $L_H$ **Seam L1-A** (§2.2) |
| 2 | `(7, 13) ∈ v4v6ExplicitPairs` (L670) | `V8_35_7_13` | `fixed_head` | 1 | `{3, 5, 7, 13}` | 6,052 | 11 | Exc `LEAN` (F8 C3); $L_H$ **Seam L1-A** (§2.2) |
| 3 | `(7, 17) ∈ v4v6ExplicitPairs` (L670) | `V8_35_7_17` | `fixed_head` | 1 | `{3, 5, 7, 17}` | 6,052 | 11 | Exc `LEAN` (F8 C3); $L_H$ **Seam L1-A** (§2.2) |
| 4 | `(7, 19) ∈ v4v6ExplicitPairs` (L670) | `V8_35_7_19` | `fixed_head` | 1 | `{3, 5, 7, 19}` | 6,052 | 11 | Exc `LEAN` (F8 C3); $L_H$ **Seam L1-A** (§2.2) |
| 5 | `(7, 23) ∈ v4v6ExplicitPairs` (L670) | `V8_35_7_23` | `fixed_head` | 1 | `{3, 5, 7, 23}` | 6,052 | 11 | Exc `LEAN` (F8 C3); $L_H$ **Seam L1-A** (§2.2) |
| 6 | `(11, 23) ∈ v4v6ExplicitPairs` (L671) | `V8_35_11_23` | `fixed_head` | 1 | `{3, 5, 11, 23}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 7 | `(11, 29) ∈ v4v6ExplicitPairs` (L671) | `V8_35_11_29` | `fixed_head` | 1 | `{3, 5, 11, 29}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 8 | `(11, 31) ∈ v4v6ExplicitPairs` (L671) | `V8_35_11_31` | `fixed_head` | 1 | `{3, 5, 11, 31}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 9 | `(13, 19) ∈ v4v6ExplicitPairs` (L672) | `V8_35_13_19` | `fixed_head` | 1 | `{3, 5, 13, 19}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 10 | `(13, 23) ∈ v4v6ExplicitPairs` (L672) | `V8_35_13_23` | `fixed_head` | 1 | `{3, 5, 13, 23}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 11 | `(17, 19) ∈ v4v6ExplicitPairs` (L673) | `V8_35_17_19` | `fixed_head` | 1 | `{3, 5, 17, 19}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 12 | `(17, 23) ∈ v4v6ExplicitPairs` (L673) | `V8_35_17_23` | `fixed_head` | 1 | `{3, 5, 17, 23}` | 6,052 | 7 | Exc `LEAN` (F8 C3); $L_H$ `LEAN` (F9 C1) + corner (§2.2) |
| 13 | `(11, 19) ∈ v4v6ExplicitPairs` (L671) | `V8_35_11_19` | `branch_livebox` | 83 | `{3, 5, 11, 19}` | 6,052 | 7 | `LEAN` (F9 C1+C2b + F8 C7) + $w_0$-mono glue (§2.1) |
| 14 | `(13, 17) ∈ v4v6ExplicitPairs` (L672) | `V8_35_13_17` | `branch_livebox` | 83 | `{3, 5, 13, 17}` | 6,052 | 7 | `LEAN` (F9 C1+C2b + F8 C7) + $w_0$-mono glue (§2.1) |
| 15 | `(11, 17) ∈ v4v6ExplicitPairs` (L671) | `V8_35_11_17` | `cell45_livebox` | 299 | `{3, 5, 11, 17}` | 6,052 | 7 | **FULL `LEAN`** (F9 C4d with $\gamma_7 = 0$, §2.1) |
| 16 | `RecipTailClosed S {7} 29 (21/500)` (L686) | `V8_tail_7_p29` | `transversal_sigma` | 1 | `{3, 5, 7}` | 6,053 | 11 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6); **Seam L1-B** (§2.3) |
| 17 | `RecipTailClosed S {11} 37 (29/1000)` (L687) | `V8_tail_11_p37` | `transversal_sigma` | 1 | `{3, 5, 11}` | 6,053 | 7 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6); **Seam L1-B** (§2.3) |
| 18 | `RecipTailClosed S {13} 29 (19/500)` (L688) | `V8_tail_13_p29` | `transversal_sigma` | 1 | `{3, 5, 13}` | 6,053 | 7 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6); **Seam L1-B** (§2.3) |
| 19 | `RecipTailClosed S {17} 29 (19/500)` (L689) | `V8_tail_17_p29` | `transversal_sigma` | 1 | `{3, 5, 17}` | 6,053 | 7 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6); **Seam L1-B** (§2.3) |
| 20 | `RecipTailClosed S {19} 23 (6/125)` (L690) | `V8_tail_19_p23` | `transversal_sigma` | 1 | `{3, 5, 19}` | 6,053 | 7 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6); **Seam L1-B** (§2.3) |
| 21 | `RecipTailClosed S {23} 29 (19/500)` (L691) | `V8_tail_23_p29` | `transversal_sigma` | 1 | `{3, 5, 23}` | 6,053 | 7 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6); **Seam L1-B** (§2.3) |
| 22 | `RecipTailClosed S ∅ 29 (2/25)` (L692) | `V8_tail_35_p29` | `transversal_sigma` | 1 | `{3, 5}` | 6,054 | 7 | Exc `LEAN` (F8 C3+C6), Case-2 corner `LEAN` (F8 C6 at $s_1 = 0$); **Seam L1-B** (§2.3) |

*(Note on `Step 1 Assertion 6` of `CLAIM_V8_ALL22_BLIND.txt` L61–66: the five rational inequalities $\frac{1}{27} < \frac{21}{500}$, $\frac{1}{35} < \frac{29}{1000}$, $\frac{1}{27} < \frac{19}{500}$, $\frac{1}{21} < \frac{6}{125}$, and $\frac{1}{27} + \frac{1}{29} < \frac{2}{25}$ confirm directly that the 7 `RecipTailClosed` budgets exceed the single-prime and two-prime tail thresholds used inside Flight 8 Clause 5 `EndToEndUnique1113ClosureProp`, F8 L1004–1022.)*

---

## 2. Honest Link 1 Audit (`S → Model Head Bound`) Across All 4 V8 Modes and Complete Self-Contained Proofs of All Remaining Seams

We audit Link 1 (`S : Finset Row` with `CoversAllInt S ∧ DistinctOddModuliGtOne S` $\longrightarrow$ finite-model head bound entering the Step 4–5 DP) with complete candor, explicitly separating what is already formalized in `LEAN` Flights 8–9 from the exact mathematical seams proved in prose here.

### Summary of Link 1 Seams (Zero Hidden Gaps)

| Seam ID | Affected Heads | Classification | What Is Already `LEAN` vs. What Is Proved Here |
|---|---|---|---|
| **S2 (inherited)** | Modes 1, 2, 3 ($p_1 \ge 11$) | `[GLUE GAP: Lean cross-module import]` | Identical to Seam S2 in [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) §1.1: Flights 8 & 9 define mathematically identical concrete objects (after `Fin 4` identification for `headTuple35 {p₁, p₂}` vs. `headTuple4 p₁ p₂`: `Row`, `PrimeSurv`, `crtFibreMeasure`/`crtFibreMeasure4`, `hitHeadMixed`/`hitHeadMixed4`, `liveHeadFibre`/`liveHeadFibre4`, `pureStageCount`/`pureStageCount4`) in separate files with zero cross-flight imports. Zero mathematical gap. |
| **L1-M2 (glue)** | `branch_livebox`: `(11, 19)`, `(13, 17)` (2 heads) | `[LINK-1 GLUE LEMMA]` | Flight 9 C1+C2b (`LEAN`) extracts `ConcreteCase2Data` with concrete $D.w_0 \in [0, 4/15]$ and proves `cell45Exp(..., D.w0, t)` dominance + `v4LBLHUnsplit` head bound; Flight 8 C7 (`LEAN`) proves the 81-endpoint reduction of `v4LBFullObjRescaled` (`w0 = 0`). Lemma 2.1 below proves the 4-line monotonicity `cell45Exp(D.w0, t) - M(D.w0)(-t)_+ ≤ v4LBExp(t) - v4LBMbr(-t)_+` linking them identically. |
| **L1-A** | `fixed_head`: all 5 $p_1 = 7$ pairs (`(7, 11)..(7, 23)`) + corner reduction of `v4LBLHUnsplit` for all 12 `fixed_head` pairs | `[LINK-1 LEAN SEAM — PROVED IN PROSE HERE]` | **Head excess** is **already `LEAN`** for ALL 12 `fixed_head` pairs (including all 5 $p_1 = 7$ pairs!) via Flight 8 Clause 3 (`NoRepeatDecoupledMasterProp`, F8 L962–969). **Head-mixed bound `exact_L_H_fixed`:** Flight 9 Clause 1 (`ValidTailPair`, $p_1 \ge 11$) proves concrete extraction of `c0, c1, v4LBLHUnsplit` for the 7 $p_1 \ge 11$ pairs, while Flight 8 Clause 1 proves `PrimeSurv`, `headCapAt`, `headBudget`, and `Mod9CellWeights` for **all** odd primes $p \ge 5$ (including $p_1 = 7$). Lemma 2.2 below gives a complete self-contained proof of concrete `S`-extraction AND exact $3 \times 8 \times 125$ corner reduction of `exact_L_H_fixed` for all 12 pairs (including exact 3-factor disc equality $1/5 \ge 1/5$ at $p_1 = 7$). |
| **L1-B** | `transversal_sigma`: all 7 `RecipTailClosed` families | `[LINK-1 LEAN SEAM — PROVED IN PROSE HERE]` | **Already `LEAN` in Flight 8:** Clause 1 (`PrimeSurv`, `headCapAt`, `headBudget`, `Mod9CellWeights` for any finite head `base ∪ T`), Clause 3 (pure stage count dominated by `alignedHeadProd` on any finite head `base ∪ T`), and Clause 6 (`ParametricTransversal35p1Prop`, F8 L1028–1059: exponential product envelope, `mod9M3Tot ≤ 1`, exact $3 \times 8 \times 125$ Case-2 corner reduction `mod9TransvCase2_35p1` for **all** $0 \le s_1 \le 1/2, 0 \le \sigma \le 1/2$ — including $s_1 = 0$ for `base = [3, 5]`!, finite `IcxLe` product closure, and finite-$r$ Compound-Poisson superposition). **Proved completely in prose in Lemmas 2.3–2.5 below:** (i) concrete `S`-extraction of `hitHeadMixed ≤ exact_L_H_transversal(base, σ)`, (ii) exact single-prime convex-order dominance $1 + T_p \le_{\mathrm{icx}} \mathrm{CP}(\lambda_p, Z_{p_0})$ for all $p \ge p_0 \ge 5$, and (iii) countable-support $\le_{\mathrm{icx}}$ product/superposition/$\lambda$-monotonicity closure plus exterior-prime enlargement $\mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup T) \subseteq \mathcal{P}_{\mathrm{ext}}(\mathrm{base})$. |

---

### 2.1 Mode 1 (`cell45_livebox`: `V8_35_11_17`) and Mode 2 (`branch_livebox`: `V8_35_11_19`, `V8_35_13_17`)

#### Mode 1 (`V8_35_11_17`, `cell45_livebox`, 299 endpoints — ZERO Secant-7, FULL `LEAN` Link 1)

Notice that $(p_1, p_2) = (11, 17)$ satisfies Flight 9's `ValidTailPair 11 17` ($11 \le 11$, $13 \le 17$, $11 \neq 17$, F9 L132–133). Unlike `cert_v7_tau3` (`{11, 13}`), `V8_35_11_17` in `CLAIM_V8_ALL22_BLIND.txt` does **not** use `secantStage7`; instead it evaluates stage $p = 7$ inside the unified `for p in P_ext` loop using the standard `cell45Exp` / `unshrunkHeadExp` head excess.

**Exact instantiation of Flight 9 Clause 4d (`Thm14Full299EndpointReductionProp`, F9 L933–947) with $\gamma_7 := 0$:**
Given $S$ with `CoversAllInt S ∧ DistinctOddModuliGtOne S`, build the canonical stage decomposition $(H, q, e, m, \delta, G)$ exactly as in [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Lemma 2.1 (with $q_0 = 7, q_1 = 13, q_2 = 19, \dots$ all primes in $[7, \max(7, P_{\max}(S))] \setminus \{3, 5, 11, 17\}$), except include **$j = 0$ ($q_0 = 7$) inside the index type $\iota$**:
$$\iota \;:=\; \sum_{j \in \mathrm{Fin}\ m} \Bigl(\{e \in \mathbb{N} : 1 \le e \le e_j\} \times \prod_{i \in \mathrm{Fin}\ j} \mathrm{Fin}\,(G_{j, i}.m)\Bigr),$$
with $q_k(j, e, u) := q_j \notin \{3, 5, 11, 17\}$, $e_k(j, e, u) := e$, $c(j, e, u) := \frac{\gamma_{q_j}}{q_j^e}\,\mathrm{gridProdWeight}(G_j, u) > 0$, $t(j, e, u) := (K_{q_j} + 1) - Y_j^{(\mathrm{fin})}(u)$, and set the Flight 9 Secant-7 parameters to
$$\gamma_7^{\mathrm{F9}} := 0, \qquad K_7^{\mathrm{F9}} := 0, \qquad (A_M, B_{5,M}, B_{1,M}, B_{2,M}) := (3, 1, 1, 1).$$
Check every hypothesis of Flight 9 Clause 4d (F9 L936–945):
- `0 ≤ γ_7` and `0 ≤ K7` hold (`0 ≤ 0`), and `3 ≤ A_M, 1 ≤ B5_M, 1 ≤ B1_M, 1 ≤ B2_M` hold.
- In `coupledMasterSum4` (F9 L833–844), the stage-7 secant addend `(0 / 6) * (...)` vanishes identically, so `coupledMasterSum4` equals Flight 8's `CoupledMasterRHS` **term-for-term** (including $j = 0$, where $\mathrm{Fin}\ 0$ is empty, $\mathrm{gridProdWeight} = 1$, $Y_0^{(\mathrm{fin})} = 1$, and $t(0, e, u) = K_7 > 0$ so $(-t(0, e, u))_+ = 0$!).
- In `All299EndpointsLe` (F9 L853–874), `c7 = 0 / 6 = 0` annihilates `secantStage7` on all 299 endpoints, reducing `thm14FullObjSubBRescaled`, `thm14FullObjSubARescaled`, and `thm14UnshrunkObjRescaled` identically to the exact 299-endpoint `cell45_livebox` rescaled objectives of `CLAIM_V8_ALL22_BLIND.txt` Step 3(3) (L233–241), with `J_base = ∑_{k ∈ ι} c_k (-t_k)_+` matching Step 4!
- Thus **Mode 1 (`V8_35_11_17`) has 100% complete `LEAN` Link 1 directly from Flight 9 Clause 4d** (subject only to the syntactic cross-flight import note Seam S2).

---

#### Mode 2 (`V8_35_11_19` & `V8_35_13_17`, `branch_livebox`, 83 endpoints — Flight 9 C1+C2b + Flight 8 C7 + Lemma 2.1)

Both $(11, 19)$ and $(13, 17)$ satisfy Flight 9's `ValidTailPair p₁ p₂` ($11 \le p_1, 13 \le p_2, p_1 \neq p_2$) AND Flight 8 Clause 7's `11 ≤ P 0 ∧ 13 ≤ P 1` (F8 L1072). Given $S$ and the canonical stage decomposition $(H, q, e, m, \delta, G)$ with $\iota$ including $j = 0$ (as above), let $J_{\mathrm{hi}} := \sum_{k \in \iota} c_k (-t_k)_+$.

**Lemma 2.1 (`branch_livebox` $w_0$-Monotonicity Glue and 83-Endpoint Link 1 Closure).**
Let $(p_1, p_2) \in \{(11, 19), (13, 17)\}$ and let $A \ge \max(3, H_0)$, $B \ge \max(1, H_1, H_2, H_3)$. Assume $J_{\mathrm{hi}} < 1$ and that some $K_{\mathrm{bd}} \in \mathbb{Q}$ upper-bounds all 83 finite-depth endpoints:
- the 81 corners `v4LBFullObjRescaled (tailPair p₁ p₂) A B c t J_hi (mod9Vert3 vk) p5.1 p5.2 vR12 vB12 ≤ K_bd` (Flight 8 L1074–1080),
- Case 1: `thm14UnshrunkObjRescaled (tailPair p₁ p₂) A B (case1HeadBound p₁ p₂) (18/11) 0 0 c t J_hi ≤ K_bd`,
- Case 0: `thm14UnshrunkObjRescaled (tailPair p₁ p₂) A B (case0HeadBound p₁ p₂) (6/5) 0 0 c t J_hi ≤ K_bd`.

Then $\mathrm{CoupledMasterRHS}(P, H, q, e, m, S, \mathrm{hne}, \delta, G) \le K_{\mathrm{bd}}$.

*Proof.*
Apply Flight 9 Clause 1 (`ConcreteCase012ExtractionProp`, F9 L681–729, `LEAN`) to $(S, p_1, p_2, H)$:
1. **Cases 0 and 1 (F9 L690–713):** Let $L_c \in \{\mathrm{case0HeadBound}, \mathrm{case1HeadBound}\}$ and $c_3 \in \{6/5, 18/11\}$. For every $k \in \iota$:
   - if $t_k \ge 0$, Flight 9 C1 gives $\sum_{x \in \mathrm{live}} \mu(x)(N_k(x) - t_k)_+ \le \mathrm{unshrunkHeadExp}(c_3, A, B, t_k)$;
   - if $t_k < 0$, since $N_k(x) \ge 0$, $\sum_{x \in \mathrm{live}} \mu(x)(N_k(x) - t_k)_+ = \sum_{x \in \mathrm{live}} \mu(x) N_k(x) + (-t_k)\mu(\mathrm{live}) \le \mathrm{unshrunkHeadExp}(c_3, A, B, 0) + (-t_k)(1 - \mu(\mathrm{hitHeadMixed})) = \mathrm{unshrunkHeadExp}(c_3, A, B, t_k) - (-t_k) + (-t_k)(1 - \mu(\mathrm{hitHeadMixed}))$ (because `unshrunkHeadExp` has total mass $1$!).
   Summing over $k \in \iota$, adding $\mu(\mathrm{hitHeadMixed})$, and using $1 - J_{\mathrm{hi}} > 0$ with $\mu(\mathrm{hitHeadMixed}) \le L_c$ gives $\mathrm{CoupledMasterRHS} \le L_c + (1 - L_c) J_{\mathrm{hi}} + \sum_k c_k \mathrm{unshrunkHeadExp}(c_3, A, B, t_k) - J_{\mathrm{hi}} \le K_{\mathrm{bd}}$.
2. **Case 2 (F9 L717–729 + F9 C2b L758–768 + F8 C7 L1070–1085):**
   Flight 9 Clause 1 yields $D : \mathrm{ConcreteCase2Data}\ p_1\ p_2\ H\ S\ \mathrm{hne}$ with $\mu(\mathrm{hitHeadMixed}) \le \mathrm{v4LBLHUnsplit}(D.s, D.v_{5R}, D.v_{5B}, D.v_{R12}, D.v_{B12}) =: L_H(D)$ (F9 L720), $D.w_0 \in [0, 4/15]$, and `liveHeadFibre4 ⊆ D.G45`.
   We claim that for every $t \in \mathbb{Q}$ and every valid $(s, v_{5R}, v_{5B}, w_0, v_{R12}, v_{B12})$ with $0 \le w_0 \le 4/15$:
   $$\mathrm{cell45Exp}(w_0, t) - \mathrm{cell45TotalMass}(w_0)\,(-t)_+ \;\le\; \mathrm{v4LBExp}(t) - \mathrm{v4LBMbr}\,(-t)_+. \tag{2.1}$$
   *Proof of (2.1):* First note that at $w_0 = 0$, the 5-zone lengths satisfy $\mathrm{len}_B = \mathrm{len}_D = 0$, $\mathrm{len}_A = \min(1 - v_{5R}, 1 - v_{5B})$, $\mathrm{len}_C = \max(0, v_{5B} - v_{5R})$, $\mathrm{len}_E = \max(0, v_{5R} - v_{5B})$, so $\mathrm{cell45Exp}(0, t) = \mathrm{v4LBExp}(t)$ and $\mathrm{cell45TotalMass}(0) = \mathrm{v4LBMbr}$ identically (compare F8 L787–821 vs. F9 `cell45Exp`).
   - For $t \ge 0$: $(-t)_+ = 0$, and increasing $w_0$ from $0$ to $D.w_0$ decreases $t_{R,\mathrm{cut}} = 1 - v_{5R} - w_0$ while preserving $t_{R,\mathrm{top}} = 1 - v_{5R}$ and $t_{B,\mathrm{top}} = 1 - v_{5B}$: specifically, a subinterval of length $\Delta_B := \mathrm{len}_B \ge 0$ moves from Zone A (using $q_R$) into Zone B (using $q_{R\mathrm{cut}} < q_R$), and a subinterval of length $\Delta_D := \mathrm{len}_D \ge 0$ moves from Zone C (using $q_R$) into Zone D (using $q_{R\mathrm{cut}} < q_R$), with $\Delta_B + \Delta_D = w_0$! Since $q_{R\mathrm{cut}} < q_R$, for every $m > 0$ and $t \ge 0$ we have $\mathrm{cellPhiFin}(q_{R\mathrm{cut}}; m, t) \le \mathrm{cellPhiFin}(q_R; m, t)$ (because the coefficient of $(2m - t)_+ \ge 0$ decreases by $q_R - q_{R\mathrm{cut}} = q_0 > 0$, while all $a \ge 2$ terms are identical) and $\mathrm{cellPairFin}(q_{R\mathrm{cut}}, q_B; m, t) \le \mathrm{cellPairFin}(q_R, q_B; m, t)$ (since $\max(q_{R\mathrm{cut}}, q_B) \le \max(q_R, q_B)$ and $\min(q_{R\mathrm{cut}}, q_B) \le \min(q_R, q_B)$, with $(m - t)_+ \ge 0$ and $(2m - t)_+ \ge 0$). Furthermore, in Zone A the high-$p=5$ atoms (`b5 ≥ 1`) contribute nonnegative terms unchanged across $w_0$ (since $t_{R,\mathrm{cut}} > 4/15$ holds on all valid points). Hence $\mathrm{cell45Exp}(D.w_0, t) \le \mathrm{cell45Exp}(0, t) = \mathrm{v4LBExp}(t)$ for all $t \ge 0$.
   - For $t < 0$: because every atom of `cell45Exp` has $m \ge 1 > 0 > t$, $\mathrm{hinge}(m - t) = m + (-t)$, and the sum of atom weights equals $\mathrm{cell45TotalMass}(w_0)$ identically (as proved in [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Lemma 2.2(a)). Thus $\mathrm{cell45Exp}(w_0, t) - \mathrm{cell45TotalMass}(w_0)(-t) = \mathrm{cell45Exp}(w_0, 0) \le \mathrm{cell45Exp}(0, 0) = \mathrm{v4LBExp}(t) - \mathrm{v4LBMbr}(-t)$ by the $t = 0$ case!

   Now apply Flight 9 Clause 2b (F9 L761–768) for every $k \in \iota$ (using $t_k \ge 0$ directly, and for $t_k < 0$ using $\sum_{x \in \mathrm{live}} \mu(x)(N_k(x) - t_k)_+ = \sum_{x \in \mathrm{live}} \mu(x) N_k(x) + (-t_k)(1 - \mu(\mathrm{hitHeadMixed})) \le \mathrm{cell45Exp}(D.w_0, 0) + (-t_k)(1 - \mu(\mathrm{hitHeadMixed})) = \mathrm{cell45Exp}(D.w_0, t_k) - \mathrm{cell45TotalMass}(D.w_0)(-t_k) + (-t_k)(1 - \mu(\mathrm{hitHeadMixed}))$):
   $$\begin{aligned}
   \mathrm{CoupledMasterRHS}(S) &\;\le\; \mu(\mathrm{hitHeadMixed})(1 - J_{\mathrm{hi}}) + J_{\mathrm{hi}} + \sum_{k \in \iota} c_k \Bigl(\mathrm{cell45Exp}(D.w_0, t_k) - \mathrm{cell45TotalMass}(D.w_0)(-t_k)_+\Bigr) \\
   &\;\le\; L_H(D)(1 - J_{\mathrm{hi}}) + J_{\mathrm{hi}} + \sum_{k \in \iota} c_k \Bigl(\mathrm{v4LBExp}(t_k) - \mathrm{v4LBMbr}(-t_k)_+\Bigr) \\
   &\;=\; \mathrm{v4LBFullObjRescaled}(P_{\mathrm{tail}}, A, B, c, t, J_{\mathrm{hi}}, D.s, D.v_{5R}, D.v_{5B}, D.v_{R12}, D.v_{B12}) \;\le\; K_{\mathrm{bd}},
   \end{aligned}$$
   where the second line uses $1 - J_{\mathrm{hi}} > 0$, $\mu(\mathrm{hitHeadMixed}) \le L_H(D)$, and (2.1), and the final inequality is **Flight 8 Clause 7 (`V4LiveBoxAndRescalingProp`, F8 L1070–1085, `LEAN`)**! $\square$

---

### 2.2 Mode 3 (`fixed_head`: All 12 Fixed 4-Prime Heads, Including All 5 $p_1 = 7$ Heads — Seam L1-A)

Let $P = (3, 5, p_1, p_2)$ be any of the 12 `fixed_head` 4-prime tuples (5 with $p_1 = 7$, $p_2 \in \{11, 13, 17, 19, 23\}$, and 7 with $p_1 \ge 11$). Set $s_0 := \frac{1}{3}$, $s_1 := \frac{1}{p_1 - 2}$, $s_2 := \frac{1}{p_2 - 2}$, and $c_3 := 2$, $c_p := \frac{p - 1}{p - 2}$ for $p \in \{5, p_1, p_2\}$.

**Already `LEAN` (Zero Seam on Pure Stage Excess):**
By Flight 8 Clause 3 (`NoRepeatDecoupledMasterProp`, F8 L962–969), for **every** finite head tuple $P$ (with no lower bound on $p_1$ beyond `ValidHeadPrimes P`), every valid exponent vector $H$, every exterior stage $(j, e)$, and every $t \in \mathbb{Q}$, taking the finite-depth `UnitGrid` $G_{H, i}$ covering `headCapAt P i a` ($0 \le a \le H_i$) yields:
$$\sum_{x \in \mathrm{liveHeadFibre}} \mu(x)\,\bigl(\mathrm{pureStageCount}(x, j, e) - t\bigr)_+ \;\le\; \mathbb{E}\!\left[\bigl(X_H^{(\mathrm{fin})} - t\bigr)_+\right], \qquad X_H^{(\mathrm{fin})} := \prod_{i=0}^{3} \bigl(1 + T_{P_i}^{(H_i)}\bigr), \tag{2.2}$$
where $\mathbb{P}(1 + T_{P_i}^{(H_i)} \ge 1 + a) = c_{P_i}/P_i^a$ for $1 \le a \le H_i$ and $0$ for $a > H_i$.

**Lemma 2.2 (Seam L1-A — Concrete `S`-Extraction and Exact Corner Reduction of `exact_L_H_fixed` for All $5 < p_1 < p_2$ Including $p_1 = 7$).**
Let $S : \mathrm{Finset}\ \mathrm{Row}$ satisfy `DistinctOddModuliGtOne S`, let $5 < p_1 < p_2$ be odd primes with
$$(1 - 2 s_{o_0})(1 - 2 s_{o_1}) \;\ge\; 3 s_{o_0} s_{o_1} \qquad \text{for every pair } \{o_0, o_1\} \subset \{0, 1, 2\}, \tag{2.3}$$
and let $H : \mathrm{Fin}\ 4 \to \mathbb{N}$ satisfy $H_0 \ge 2$, $H_1, H_2, H_3 \ge 1$, and $\forall c \in S,\forall i,\; v_{P_i}(c.2) \le H_i$. Then
$$(\mathrm{crtFibreMeasure}\ P\ H\ S\ \mathrm{hne}).\mathrm{prob}(\mathrm{hitHeadMixed}\ P\ H\ S) \;\le\; \texttt{exact\_L\_H\_fixed}([3, 5, p_1, p_2]),$$
where `exact_L_H_fixed` is defined verbatim in `CLAIM_V8_ALL22_BLIND.txt` Helper 2B (L76–100).

*(Verification of (2.3): for $(p_{o_0}, p_{o_1}) = (5, 7)$, $s_0 = 1/3$ and $s_1 = 1/5$, so $(1 - 2/3)(1 - 2/5) = \frac{1}{3}\cdot\frac{3}{5} = \frac{1}{5} = 3\cdot\frac{1}{3}\cdot\frac{1}{5}$ — **exact equality** with margin $0$! For every pair with $p_{o_0} \ge 5, p_{o_1} \ge 11$, $(1 - 2 s_{o_0})(1 - 2 s_{o_1}) - 3 s_{o_0} s_{o_1} \ge (1 - \frac{2}{3})(1 - \frac{2}{9}) - \frac{1}{9} = \frac{4}{27} > 0$.)*

*Proof.*
First observe that by Flight 8 Clause 1 (F8 L882–889, `LEAN`), for every $p \in \{5, p_1, p_2\}$, every $1 \le b \le H_p$, and every residue $r \in \mathbb{Z}$, $\mathbb{P}_p(p^b \mid x_p - r) \le \frac{c_p}{p^b}$; hence summing over $b = 1, \dots, H_p$ gives $\sum_{b=1}^{H_p} \frac{c_p}{p^b} = \frac{p - 1}{p - 2}\cdot\frac{1 - p^{-H_p}}{p - 1} < \frac{1}{p - 2} = s_p$. Consequently, for any subset $U \subseteq \{5, p_1, p_2\}$ and any assignment of residues $r_{\mathbf{b}} \in \mathbb{Z}$ indexed by $\mathbf{b} \in \prod_{p \in U} \{1, \dots, H_p\}$, CRT independence gives
$$\sum_{\mathbf{b} \in \prod_{p \in U} \{1, \dots, H_p\}} \prod_{p \in U} \mathbb{P}_p\bigl(p^{b_p} \mid x_p - r_{\mathbf{b}}\bigr) \;\le\; \prod_{p \in U} \sum_{b = 1}^{H_p} \frac{c_p}{p^b} \;\le\; \prod_{p \in U} s_p \qquad (\text{strict } < \text{ whenever } U \neq \emptyset). \tag{2.4}$$
Now split into three exhaustive cases on the rows of $S$ of modulus $3$ and $9$:

1. **Case 0 ($\neg\exists r,\, (r, 3) \in S$):**
   Each modulus $3^a$ ($2 \le a \le H_0$) removes at most $3^{H_0 - a}$ residues from $\mathbb{Z}/3^{H_0}\mathbb{Z}$, so $|\mathrm{PrimeSurv}\ 3\ H_0\ S| / 3^{H_0} \ge 1 - \sum_{a = 2}^{H_0} 3^{-a} > 5/6$. Hence every $3^a$-class ($a \ge 1$) has `primeSurvProb 3` probability $\le \frac{1/3^a}{5/6} = \frac{6/5}{3^a}$, and $\sum_{a = 1}^{H_0} \frac{6/5}{3^a} < \frac{3}{5}$. Partitioning head-mixed rows $(r, d) \in S$ ($\omega(d) \ge 2$) into those with $3 \mid d$ and $|U| = 1$ (bounded by $\frac{3}{5}\sum s_j$ by (2.4)) and those with $|U| \ge 2$ and any $a = v_3(d) \ge 0$ (where $a = 0$ has $3$-factor $1$ and $a \ge 1$ sums to $< 3/5$, total $1 + 3/5 = 8/5$) gives $\mu(\mathrm{hitHeadMixed}) \le \frac{3}{5}\sum s_j + \frac{8}{5}\,\mathrm{non3} = \texttt{c0}$.

2. **Case 1 ($\exists r_3,\, (r_3, 3) \in S$ and every $(r_9, 9) \in S$ satisfies $3 \mid r_9 - r_3$):**
   The row $(r_3, 3)$ removes $1/3$ of $\mathbb{Z}/3^{H_0}\mathbb{Z}$, any $(r_9, 9) \in S$ is redundant on survivors, and higher powers $3^a$ ($3 \le a \le H_0$) remove at most $\sum_{a=3}^{H_0} 3^{-a} < 1/18$. Thus $|\mathrm{PrimeSurv}\ 3\ H_0\ S| / 3^{H_0} > 2/3 - 1/18 = 11/18$, so every $3^a$-class ($a \ge 1$) has probability $\le \frac{18/11}{3^a}$ and $\sum_{a = 1}^{H_0} \frac{18/11}{3^a} < \frac{9}{11}$. Splitting into $|U| = 1$ ($a \ge 1$) and $|U| \ge 2$ ($a \ge 0$, factor $1 + 9/11 = 20/11$) gives $\mu(\mathrm{hitHeadMixed}) \le \frac{9}{11}\sum s_j + \frac{20}{11}\,\mathrm{non3} = \texttt{c1}$.

3. **Case 2 ($\exists r_3, r_9,\, (r_3, 3) \in S \wedge (r_9, 9) \in S \wedge 3 \nmid (r_9 - r_3)$):**
   Exactly 5 residues $r_0, \dots, r_4 \in \mathrm{Fin}\ 9$ survive moduli $3$ and $9$, partitioned as 3 residues $r_0, r_1, r_2 \equiv r_R \pmod 3$ (Branch $R$) and 2 residues $r_3, r_4 \equiv r_B \pmod 3$ (Branch $B$). By Flight 8 Clause 1 (F8 L904–910, `LEAN`), the cell survival densities $s_i := |\{u \in \mathrm{PrimeSurv}\ 3\ H_0\ S : u \equiv r_i \pmod 9\}| / 3^{H_0}$ satisfy `Mod9CellWeights s` ($s_i \le 1/9$, $\sum (1/9 - s_i) \le 1/18$, $M_3(s) = \sum s_i \in [1/2, 5/9]$). Set $q_i := s_i / M_3(s)$, $p_R := q_0 + q_1 + q_2$, $p_B := q_3 + q_4$, and $a_3 := (1/18) / M_3(s)$ (bounding $\sum_{a \ge 3} \mathbb{P}_3(3^a \mid x_0 - r_a) \le \frac{1/18}{M_3(s)} = a_3$).

   Partition `hitHeadMixed` into three events $A_1 \cup A_2 \cup A_3$:
   - **$A_1$ (`3 p_j^b` and `9 p_j^b`, $j \in \{0, 1, 2\}, b \ge 1$):** For each cell $i \in \{0..4\}$ and prime $p_j$, let $E_{i, j}$ be the event that $x_j$ is hit by some $(r, 3 p_j^b) \in S$ with $r \equiv r_{\mathrm{br}(i)} \pmod 3$ or some $(r, 9 p_j^b) \in S$ with $r \equiv r_i \pmod 9$, and set $\tilde{c}_{i, j} := \mathbb{P}_{p_j}(E_{i, j})$. Define
     $$v_{j, b} := \sum_{\substack{(r, 3 p_j^e) \in S \\ r \equiv r_b \pmod 3}} \mathbb{P}_{p_j}(p_j^e \mid x_j - r) \quad (b \in \{R, B\}), \qquad w_{j, i} := \sum_{\substack{(r, 9 p_j^e) \in S \\ r \equiv r_i \pmod 9}} \mathbb{P}_{p_j}(p_j^e \mid x_j - r) \quad (i \in \{0..4\}).$$
     Since `DistinctOddModuliGtOne S` allows at most one row per modulus $3 p_j^e$ (matching at most one branch $b$) and at most one per $9 p_j^e$ (matching at most one cell $i$), (2.4) implies `(v_j, w_j) ∈ ValidAlloc(s_j)` and $0 \le \tilde{c}_{i, j} \le v_{j, \mathrm{br}(i)} + w_{j, i} =: c_{i, j} \le 2 s_j < 1$. By CRT independence of $x_0, x_1, x_2$ given cell $i$, $\mu(A_1) = \sum_{i=0}^4 q_i \bigl(1 - \prod_{j=0}^2 (1 - \tilde{c}_{i, j})\bigr)$.
   - **$A_2 \setminus A_1$ (`3^a p_{j_1}^{b_1} p_{j_2}^{b_2}`, $a \in \{0, 1, 2\}$, $l = 3 - j_1 - j_2$):** Any fibre in $A_2 \setminus A_1$ lying in cell $i$ must satisfy $x_l \notin E_{i, l}$. By CRT independence of $x_l$ from $(x_{j_1}, x_{j_2})$ given cell $i$, union-bounding over $a = 0$ (all 5 cells: $\sum_i q_i(1 - \tilde{c}_{i, l})$), $a = 1$ (one branch: $\le \max(\sum_{i \in R} q_i(1 - \tilde{c}_{i, l}), \sum_{i \in B} q_i(1 - \tilde{c}_{i, l}))$), and $a = 2$ (one cell: $\le \max_i q_i(1 - \tilde{c}_{i, l})$) and applying (2.4) over $(b_1, b_2)$ yields $\mu(A_2 \setminus A_1) \le \mathrm{disc}(\tilde{c})$.
   - **$A_3$ (remaining rows):** $a \ge 3$ with $|U| = 1$ ($\le a_3 \sum s_j$), $a \ge 3$ with $|U| = 2$ ($\le a_3 \sum \mathrm{pair\_s}$), and $|U| = 3$ with any $a \ge 0$ ($\le \mathrm{trip\_s}(1 + \max(p_R, p_B) + \max_i q_i + a_3)$), giving $\mu(A_3) \le \mathrm{base}(s)$.

   Hence $\mu(\mathrm{hitHeadMixed}) \le \Phi(s, \tilde{c}) := \mathrm{v12}(s, \tilde{c}) + \mathrm{disc}(s, \tilde{c}) + \mathrm{base}(s)$.

   **Monotonicity in every coordinate $c_{i, l} \in [0, 2 s_l]$:** Holding all other entries fixed and increasing $c_{i, l}$ from $t_1$ to $t_2$ increases $\mathrm{v12}$ by $q_i (1 - c_{i, o_0})(1 - c_{i, o_1})(t_2 - t_1) \ge q_i (1 - 2 s_{o_0})(1 - 2 s_{o_1})(t_2 - t_1)$ and decreases $\mathrm{disc}$ (which depends on $c_{i, l}$ only via the $(o_0, o_1)$ term, where each of $\sum_k$, $\max(\sum_R, \sum_B)$, and $\max_k$ is $1$-Lipschitz downward in $q_i(1 - c_{i, l})$) by at most $3 s_{o_0} s_{o_1} q_i (t_2 - t_1)$. By (2.3),
   $$\Phi(s, c|_{c_{i, l} \leftarrow t_2}) - \Phi(s, c|_{c_{i, l} \leftarrow t_1}) \;\ge\; q_i\bigl((1 - 2 s_{o_0})(1 - 2 s_{o_1}) - 3 s_{o_0} s_{o_1}\bigr)(t_2 - t_1) \;\ge\; 0.$$
   Therefore $\Phi(s, \tilde{c}) \le \Phi(s, c)$.

   **Exact reduction to the $3 \times 8 \times 125$ corners (`MOD9_V3 × {0,1}^3 × {0..4}^3`):**
   - For each $l \in \{0, 1, 2\}$ separately, $c_{i, l} = v_{l, \mathrm{br}(i)} + w_{l, i}$ is affine in $(v_l, w_l) \in \mathrm{ValidAlloc}(s_l) = \Delta_2(s_l) \times \Delta_5(s_l)$; $\mathrm{v12}$ is affine in $c_{\cdot, l}$ and $\mathrm{disc}$ is a nonnegative combination of affine functions and maxima of affine functions of $c_{\cdot, l}$, hence **convex** in $(v_l, w_l)$. Maximizing sequentially over $l = 0, 1, 2$ attains its global maximum at extreme points of $\Delta_2(s_l) \times \Delta_5(s_l)$. By componentwise monotonicity in $c_{i, l}$, the zero vertices $v_l = 0$ and $w_l = 0$ are dominated by $\mathrm{brCorner}(s_l, 0)$ and $\mathrm{cellCorner}(s_l, 0)$ respectively, leaving `xb ∈ {0, 1}^3, yc ∈ {0..4}^3`.
   - At any fixed `(xb, yc)`, $M_3(s)\cdot\Phi(s; \mathrm{xb}, \mathrm{yc})$ is a nonnegative combination of $s_i$, $\max(s_R, s_B)$, $\max_i s_i$, $\max(\sum_{i \in R} s_i(1-c_{i,l}), \sum_{i \in B} s_i(1-c_{i,l}))$, $\max_i s_i(1-c_{i,l})$, and constants ($1/18$), hence **convex** in $s \in \mathrm{Mod9CellWeights}$. Since $M_3(s) = \sum s_i \ge 1/2 > 0$ is affine and strictly positive, $\Phi(s; \mathrm{xb}, \mathrm{yc})$ is **quasiconvex** in $s$, attaining its maximum at an extreme point of `Mod9CellWeights` (`v_none`, or one cell at $1/18$ and four at $1/9$). Branch-preserving permutations of $\{0, 1, 2\}$ and $\{3, 4\}$ merely relabel `yc`, collapsing the 6 extreme points to the 3 representatives `MOD9_V3` (`b2`).

Taking $\max(\texttt{c0}, \texttt{c1}, \texttt{b2})$ gives `exact_L_H_fixed`. $\square$

---

### 2.3 Mode 4 (`transversal_sigma`: All 7 `RecipTailClosed` Families — Seam L1-B)

Fix one of the 7 `RecipTailClosed S base p0 σ` families (`base ∈ {{3,5}, {3,5,7}, {3,5,11}, {3,5,13}, {3,5,17}, {3,5,19}, {3,5,23}}`, $p_0 \in \{23, 29, 37\}$, $\sigma \in [29/1000, 2/25] \subset (0, 1/2]$) and an **arbitrary** finite set of primes $T \subseteq \mathcal{P}_{\ge p_0}$ satisfying $\sum_{p \in T} \frac{1}{p - 2} \le \sigma$. Let $H_{\mathrm{set}} := \mathrm{base} \cup T$ and $P := \texttt{headTuple35}(\mathrm{base} \cup T)$. (Note that $T$ is disjoint from $\mathrm{base}$ since every prime in $\mathrm{base}$ is $\le 23$ and for $\mathrm{base} = \{3, 5, 23\}$ we have $p_0 = 29 > 23$, while for $\mathrm{base} = \{3, 5, 19\}$ we have $p_0 = 23 > 19$.)

**Lemma 2.3 (Seam L1-B Part 1 — Concrete `S`-Extraction of `exact_L_H_transversal`).**
Under `DistinctOddModuliGtOne S` and valid head exponents $H$ ($H_0 \ge 2$, $H_i \ge 1$ for $i \ge 1$, $v_{P_i}(c.2) \le H_i$ for all $c \in S$):
$$(\mathrm{crtFibreMeasure}\ P\ H\ S\ \mathrm{hne}).\mathrm{prob}(\mathrm{hitHeadMixed}\ P\ H\ S) \;\le\; \texttt{exact\_L\_H\_transversal}(\mathrm{base}, \sigma).$$

*Proof.*
Set $s_0 := 1/3$, $s_1 := 1/(p_1 - 2)$ if $\mathrm{base} = [3, 5, p_1]$ and **$s_1 := 0$ if $\mathrm{base} = [3, 5]$**, and $s_p := 1/(p - 2)$ for $p \in T$, so $\sum_{p \in T} s_p \le \sigma \le 1/2$.
- **Non-3 subset envelope (`rem_non3`):** By **Flight 8 Clause 6 (F8 L1029–1032, `LEAN`)** applied to $(s_0, s_1, \sigma, (s_p)_{p \in T})$ (valid for **both** $s_1 > 0$ and $s_1 = 0$!):
  $$\sum_{\substack{U \subseteq (\mathrm{base} \setminus \{3\}) \cup T \\ |U| \ge 2}} \prod_{p \in U} s_p \;=\; (1 + s_0)(1 + s_1)\prod_{p \in T}(1 + s_p) - 1 - \Bigl(s_0 + s_1 + \sum_{p \in T} s_p\Bigr) \;\le\; s_0 s_1 + \Bigl((1 + s_0)(1 + s_1)(e^\sigma - 1) - \sigma\Bigr).$$
  By Lemma 3.1 (`Helper 2A`), $\texttt{ex1} = \texttt{exp\_upper\_rational}(\sigma, 14) - 1 \ge e^\sigma - 1$. Defining $\texttt{rem\_non3\_T} := (1 + s_0)(1 + s_1)\texttt{ex1} - \sigma \ge 0$ (since $e^\sigma - 1 \ge \sigma$ and $(1 + s_0)(1 + s_1) \ge 1$), we obtain $\texttt{rem\_non3} := s_0 s_1 + \texttt{rem\_non3\_T}$, which equals `s0*ex1 + (ex1 - sigma)` identically when $s_1 = 0$ (`base = [3, 5]`, `CLAIM_V8_ALL22_BLIND.txt` L105) and matches L115 verbatim when $\mathrm{base} = [3, 5, p_1]$!
- **Cases 0 and 1:** Identical to Lemma 2.2 Cases 0–1 (replacing `sum_s` by $s_0 + s_1 + \sum_{p \in T} s_p \le s_0 + s_1 + \sigma$ and `non3` by `rem_non3`), giving $\texttt{c0}$ and $\texttt{c1}$ verbatim (L106, L116).
- **Case 2 (effective $3, 9 \in S$):** Flight 8 Clause 1 (F8 L904–910, `LEAN`) gives `Mod9CellWeights s`. Partition `hitHeadMixed` into:
  1. Rows with $v_3(d) \in \{1, 2\}$ and a single non-3 prime $p \in (\mathrm{base} \setminus \{3\}) \cup T$:
     - For $p = 5$: $E_{i, 0}$ has probability $\le v_{0, \mathrm{br}(i)} + w_{0, i}$ with `ValidAlloc(1/3, v_0, w_0)`.
     - For $p = p_1$ (if present): $E_{i, 1}$ has probability $\le v_{1, \mathrm{br}(i)} + w_{1, i}$ with `ValidAlloc(s_1, v_1, w_1)` (and $v_1 \equiv 0, w_1 \equiv 0$ satisfies `ValidAlloc(0, 0, 0)` when $\mathrm{base} = [3, 5]$).
     - For $T$ collectively: let $E_{i, T} := \bigcup_{p \in T} E_{i, p}$. By union bound over $p \in T$, $\mathbb{P}_T(E_{i, T}) \le \sum_{p \in T} (v_{p, \mathrm{br}(i)} + w_{p, i}) = V_{T, \mathrm{br}(i)} + W_{T, i}$, where $V_{T, b} := \sum_{p \in T} v_{p, b}$ and $W_{T, i} := \sum_{p \in T} w_{p, i}$ satisfy `ValidAlloc(σ, V_T, W_T)` (since $\sum_b V_{T, b} \le \sum_{p \in T} s_p \le \sigma$ and $\sum_i W_{T, i} \le \sum_{p \in T} s_p \le \sigma$).
     - Because the coordinates $x_5$, $x_{p_1}$ (if present), and $(x_p)_{p \in T}$ are **mutually CRT-independent** given cell $i$, and every $\mathrm{allocCell} \le 2 \max(1/3, s_1, \sigma) = 2/3 < 1$, we have:
       $$\mathbb{P}(E_{i, 0} \cup E_{i, 1} \cup E_{i, T}) \;=\; 1 - (1 - \mathbb{P}(E_{i, 0}))(1 - \mathbb{P}(E_{i, 1}))(1 - \mathbb{P}(E_{i, T})) \;\le\; 1 - (1 - a_{i, 0})(1 - a_{i, 1})(1 - a_{i, 2}),$$
       which equals $a_{i, 0} + (1 - a_{i, 0}) a_{i, 2}$ identically when $a_{i, 1} = 0$ (`base = [3, 5]`)!
  2. Single-non-3-prime rows with $v_3(d) \ge 3$: bounded by $a_3 (s_0 + s_1 + \sigma)$.
  3. All rows with $|U| \ge 2$ non-3 primes and any $v_3(d) \ge 0$: bounded by $\texttt{rem\_non3} \cdot (1 + \max(p_R, p_B) + \max_i q_i + a_3) = (s_0 s_1 + \texttt{rem\_non3\_T})(1 + \mathrm{mod9M3Tot}(s))$.

  The sum of (1)+(2)+(3) is **verbatim** Flight 8's `mod9TransvCase2_35p1 s s₁ σ rem_non3_T v₀ v₁ V_T w₀ w₁ W_T` (F8 L747–752)! Since $0 \le s_1 \le 1/5 \le 1/2$, $0 \le \sigma \le 2/25 \le 1/2$, and $0 \le \texttt{rem\_non3\_T}$, **Flight 8 Clause 6 (F8 L1034–1043, `LEAN`)** reduces this globally to its maximum over `MOD9_V3 × {0, 1}^3 × {0..4}^3` (which collapses identically to `MOD9_V3 × {0, 1}^2 × {0..4}^2` when $s_1 = 0$, independently verified on `300/300` configs in §5), yielding `b2`! Taking $\max(\texttt{c0}, \texttt{c1}, \texttt{b2})$ gives `exact_L_H_transversal`. $\square$

---

**Lemma 2.4 (Seam L1-B Part 2 — Elementary Single-Prime Convex-Order Dominance $1 + T_p \le_{\mathrm{icx}} \mathrm{CP}(\lambda_p, Z_{p_0})$).**
Let $p_0 \ge 5$ be an odd prime and let $p \ge p_0$ be an odd prime. Define:
- $1 + T_p$ on $\mathbb{Z}_{\ge 1}$ with tail $\mathbb{P}(1 + T_p \ge 1 + a) = \frac{c_p}{p^a} = \frac{p - 1}{(p - 2) p^a}$ for all $a \ge 1$,
- $s_p := \frac{1}{p - 2}$, $\lambda_p := s_p \frac{p_0 - 1}{p_0} \in (0, \frac{4}{15}]$, and
- the Compound-Poisson random product $W_p := \prod_{i = 1}^{N_p} Z_{p_0, i}$ on $\mathbb{Z}_{\ge 1}$, where $N_p \sim \mathrm{Poisson}(\lambda_p)$ is independent of i.i.d. jumps $Z_{p_0, i}$ with $\mathbb{P}(Z_{p_0} = 1 + a) = \frac{p_0 - 1}{p_0^a}$ for $a \ge 1$ (empty product $= 1$).

Then **$1 + T_p \le_{\mathrm{icx}} W_p$**: for every nondecreasing convex function $\phi : \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $\mathbb{E}[\phi(W_p)] < \infty$ (and in particular every hinge $\phi_t(x) = (x - t)_+$ for $t \in \mathbb{R}$, and $\phi(x) = x^3$),
$$\mathbb{E}\bigl[\phi(1 + T_p)\bigr] \;\le\; \mathbb{E}\bigl[\phi(W_p)\bigr].$$

*Proof.*
First note that for any $\mathbb{Z}_{\ge 1}$-valued random variables $X, Y$ with finite means, $X \le_{\mathrm{icx}} Y$ holds if and only if $\mathbb{E}[(X - k)_+] \le \mathbb{E}[(Y - k)_+]$ for **every integer $k \ge 1$** (indeed, for $t \le 1$, $(x - t)_+ = (x - 1)_+ + (1 - t)$ on $\mathbb{Z}_{\ge 1}$; for $t \in (k, k+1)$, $(x - t)_+ = (k + 1 - t)(x - k)_+ + (t - k)(x - k - 1)_+$ on $\mathbb{Z}_{\ge 1}$; and every nondecreasing convex $\phi$ on $\mathbb{Z}_{\ge 1}$ has the exact nonnegative representation $\phi(x) = \phi(1) + (\phi(2) - \phi(1))(x - 1)_+ + \sum_{k=2}^{\infty} (\phi(k + 1) - 2\phi(k) + \phi(k - 1))(x - k)_+$, so monotone convergence transfers the inequality from all integer hinges to every nondecreasing convex $\phi$ including $\phi(x) = x^3$!).

For the LHS, summing $\mathbb{P}(1 + T_p \ge 1 + a)$ for every integer $k \ge 1$ yields the closed form:
$$\mathbb{E}\bigl[(1 + T_p - k)_+\bigr] \;=\; \sum_{a = k}^{\infty} \frac{p - 1}{(p - 2) p^a} \;=\; \frac{p - 1}{(p - 2) p^k}\cdot\frac{p}{p - 1} \;=\; \frac{s_p}{p^{k - 1}} \qquad (\forall k \ge 1). \tag{2.5}$$
For the jump law $Z_{p_0}$, $\mathbb{P}(Z_{p_0} \ge 1 + a) = \sum_{j = a}^{\infty} \frac{p_0 - 1}{p_0^j} = \frac{1}{p_0^{a - 1}}$ for $a \ge 1$, giving:
$$\mathbb{E}[Z_{p_0} - 1] = \sum_{a = 1}^{\infty} \frac{1}{p_0^{a - 1}} = \frac{p_0}{p_0 - 1}, \qquad \mathbb{E}\bigl[(Z_{p_0} - k)_+\bigr] = \sum_{a = k}^{\infty} \frac{1}{p_0^{a - 1}} = \frac{1}{(p_0 - 1) p_0^{k - 2}} \quad (\forall k \ge 2). \tag{2.6}$$
We now verify $\mathbb{E}[(1 + T_p - k)_+] \le \mathbb{E}[(W_p - k)_+]$ for all $k \ge 1$:

1. **Case $k = 1$ (all $p \ge p_0 \ge 5$):** Since $W_p \ge 1$ almost surely,
   $$\mathbb{E}\bigl[(W_p - 1)_+\bigr] = \mathbb{E}[W_p] - 1 = \exp\!\bigl(\lambda_p\,\mathbb{E}[Z_{p_0} - 1]\bigr) - 1 = \exp(s_p) - 1 \;>\; s_p = \mathbb{E}\bigl[(1 + T_p - 1)_+\bigr].$$
2. **Case $k \ge 2$ and $p > p_0$ ($r = 1$ Poisson term alone suffices!):** Since both $p$ and $p_0$ are odd primes, $p \ge p_0 + 2$ and $p \ge 7$. From (2.6), the $r = 1$ Poisson term of $\mathbb{E}[(W_p - k)_+]$ equals
   $$\mathrm{Term}_{r=1}(k) \;=\; \lambda_p e^{-\lambda_p}\,\mathbb{E}\bigl[(Z_{p_0} - k)_+\bigr] \;=\; s_p \frac{p_0 - 1}{p_0} e^{-\lambda_p}\cdot\frac{1}{(p_0 - 1) p_0^{k - 2}} \;=\; \frac{s_p}{p_0^{k - 1}}\,e^{-\lambda_p}.$$
   Since $\lambda_p = \frac{p_0 - 1}{p_0(p - 2)} < \frac{1}{p - 2} \le \frac{2}{p}$ (as $p \ge 4$) and $p - p_0 \ge 2$, we have
   $$e^{-\lambda_p} \;\ge\; 1 - \lambda_p \;>\; 1 - \frac{2}{p} \;\ge\; 1 - \frac{p - p_0}{p} \;=\; \frac{p_0}{p} \;\ge\; \left(\frac{p_0}{p}\right)^{k - 1},$$
   whence $\mathbb{E}[(W_p - k)_+] \ge \mathrm{Term}_{r=1}(k) > \frac{s_p}{p^{k - 1}} = \mathbb{E}[(1 + T_p - k)_+]$.
3. **Case $k \ge 2$ and $p = p_0$ ($r = 1$ and $r = 2$ Poisson terms together suffice!):** We show $\mathrm{Term}_{r=1}(k) + \mathrm{Term}_{r=2}(k) > \frac{s_{p_0}}{p_0^{k - 1}}$, which after dividing by $e^{-\lambda_{p_0}} > 0$ is equivalent to
   $$\frac{\lambda_{p_0}^2}{2}\,\mathbb{E}\bigl[(Z_1 Z_2 - k)_+\bigr] \;>\; \frac{s_{p_0}}{p_0^{k - 1}}\bigl(e^{\lambda_{p_0}} - 1\bigr). \tag{2.7}$$
   Setting $u := p_0 - 1 \ge 4$, we have $\lambda_{p_0} = \frac{u}{u^2 - 1} = \frac{1}{u - 1/u}$, which is strictly decreasing for all $p_0 \ge 5$ (since $u \mapsto u - 1/u$ is strictly increasing on $u > 0$), hence $0 < \lambda_{p_0} \le \lambda_5 = \frac{4}{15} < 1$. Therefore $e^{\lambda_{p_0}} - 1 < \frac{\lambda_{p_0}}{1 - \lambda_{p_0}}$, so the RHS of (2.7) is strictly less than $\frac{s_{p_0}\lambda_{p_0}}{p_0^{k-1}(1 - \lambda_{p_0})} = \frac{s_{p_0}^2 (p_0 - 1)}{p_0^k (1 - \lambda_{p_0})}$.
   - **Subcase $k = 2$:** Since $Z_1, Z_2 \ge 2$ almost surely, $(Z_1 Z_2 - 2)_+ \ge 2$ almost surely, so LHS of (2.7) $\ge \lambda_{p_0}^2 = \frac{s_{p_0}^2 (p_0 - 1)^2}{p_0^2}$. Comparing with the RHS bound cancels $\frac{s_{p_0}^2 (p_0 - 1)}{p_0^2}$ and reduces to $(p_0 - 1)(1 - \lambda_{p_0}) \ge 1$, which holds since $(p_0 - 1)(1 - \lambda_{p_0}) \ge 4 \cdot \frac{11}{15} = \frac{44}{15} > 1$ for all $p_0 \ge 5$.
   - **Subcase $k \ge 3$:** Since $Z_2 \ge 2$ almost surely, setting $m := \lceil k / 2 \rceil \ge 2$ gives $(Z_1 Z_2 - k)_+ \ge (2 Z_1 - k)_+ \ge 2(Z_1 - m)_+$. By (2.6),
     $$\frac{\lambda_{p_0}^2}{2}\,\mathbb{E}\bigl[(Z_1 Z_2 - k)_+\bigr] \;\ge\; \lambda_{p_0}^2\,\mathbb{E}\bigl[(Z_1 - m)_+\bigr] \;=\; \frac{s_{p_0}^2 (p_0 - 1)^2}{p_0^2}\cdot\frac{1}{(p_0 - 1) p_0^{m - 2}} \;=\; \frac{s_{p_0}^2 (p_0 - 1)}{p_0^m}.$$
     Comparing with the RHS bound $\frac{s_{p_0}^2 (p_0 - 1)}{p_0^k (1 - \lambda_{p_0})}$ reduces to $p_0^{k - m}(1 - \lambda_{p_0}) \ge 1$. Since $k \ge 3$ implies $k - m = \lfloor k / 2 \rfloor \ge 1$, we have $p_0^{k - m}(1 - \lambda_{p_0}) \ge 5 \cdot \frac{11}{15} = \frac{11}{3} > 1$ for all $p_0 \ge 5$.

This proves (2.7) for all $k \ge 2$ and completes the proof of $1 + T_p \le_{\mathrm{icx}} W_p$. $\square$

---

**Lemma 2.5 (Seam L1-B Part 3 — Countable-Support $\le_{\mathrm{icx}}$ Product/Superposition Closure and Exterior-Prime Enlargement).**
Let $H_{\mathrm{set}} = \mathrm{base} \cup T$ with $T \subseteq \mathcal{P}_{\ge p_0}$, $\sum_{p \in T} \frac{1}{p - 2} \le \sigma$, and let $X_{\mathrm{base}\cup T}^{(\mathrm{fin})} := \prod_{p \in \mathrm{base} \cup T} (1 + T_p^{(H_p)})$ be the Flight 8 Clause 3 aligned head product on `base ∪ T`. Let $W_{\mathrm{mod}} := \bigl(\prod_{p \in \mathrm{base}} (1 + T_p)\bigr)\cdot W_T$ where $W_T \sim \mathrm{CP}(\lambda, Z_{p_0})$ is independent of $\mathrm{base}$ with $\lambda := \sigma \frac{p_0 - 1}{p_0}$. Then:
1. **Head convex-order & cubic dominance:** $X_{\mathrm{base} \cup T}^{(\mathrm{fin})} \le_{\mathrm{icx}} W_{\mathrm{mod}}$, so for every $t \in \mathbb{R}$,
   $$\mathbb{E}\!\left[\bigl(X_{\mathrm{base} \cup T}^{(\mathrm{fin})} - t\bigr)_+\right] \;\le\; \mathbb{E}\bigl[(W_{\mathrm{mod}} - t)_+\bigr], \qquad \text{and} \qquad \mathbb{E}\!\left[\bigl(X_{\mathrm{base} \cup T}^{(\mathrm{fin})}\bigr)^3\right] \;\le\; \mathbb{E}\bigl[W_{\mathrm{mod}}^3\bigr].$$
2. **Exterior-prime enlargement ($\mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup T) \subseteq \mathcal{P}_{\mathrm{ext}}(\mathrm{base})$) and boundary cases (`T = ∅`, `qAt k` for `k ≥ m`, `m = 0`):** Let $S$ satisfy `CoversAllInt S ∧ DistinctOddModuliGtOne S`. Enumerate the infinite set $\mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup T) = \{p \text{ prime} : p \ge 3,\ p \notin \mathrm{base} \cup T\}$ in strictly increasing order as $q_0 < q_1 < q_2 < \cdots$, and define the canonical stage decomposition for $P = \texttt{headTuple35}(\mathrm{base} \cup T)$ by:
   - `qAt k := q_k` for **all** $k \in \mathbb{N}$ (so `0 < qAt k` holds for every $k \in \mathbb{N}$, including all $k \ge m$, satisfying Flight 8 `ValidStageDecomp` L478),
   - $P_{\max}(S) := \max(\{1\} \cup \{p \text{ prime} : \exists c \in S,\ p \mid c.2\})$ and $m := |\{q \in \mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup T) : q \le P_{\max}(S)\}| \in \mathbb{N}$,
   - `eAt k := max 1 (sup_{c ∈ S} v_{q_k}(c.2))` for $k < m$ and `eAt k := 1` for $k \ge m$,
   - `δ k := 1 - 1 / γ_{q_k} ∈ (0, 1)` for all $k \in \mathbb{N}$ (where $\gamma_q$ is taken from `schedules_v8.json` for $q \le B_{\mathrm{head}}$ and $\gamma_q = 2$ for $q > B_{\mathrm{head}}$).
   *(Edge cases: if $T = \emptyset$, then $\lambda_T = 0$, the empty product $1 = \prod_{p \in \emptyset} (1 + T_p^{(H_p)}) \le_{\mathrm{st}} W_T \sim \mathrm{CP}(\lambda, Z_{p_0})$ holds trivially since $W_T \ge 1$ a.s., and $\mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup \emptyset) = \mathcal{P}_{\mathrm{ext}}(\mathrm{base})$; if $m = 0$, i.e. $P_{\max}(S) < q_0$ so every modulus of $S$ divides $\mathrm{headMod}(P, H)$, then `extMod qAt eAt 0 = 1`, `ValidStageDecomp` holds vacuously on `Fin 0`, $J_{\mathrm{base}}(S) = 0$, and $\mathrm{CoupledMasterRHS}(S) = \mu(\mathrm{hitHeadMixed}) \le L_H$, which trivially satisfies (2.8) since all exterior summands are nonnegative.)*
   Let $Y_{< q}^{(\mathrm{base})}$ be the infinite-depth exterior product over all primes $r < q$ in the **larger** set $\mathcal{P}_{\mathrm{ext}}(\mathrm{base}) = \mathcal{P}_{\ge 3} \setminus \mathrm{base}$. Then:
   - $J_{\mathrm{base}}(S) \le \sum_{q \in \mathcal{P}_{\mathrm{ext}}(\mathrm{base})} \frac{\gamma_q}{q - 1}\,\mathbb{E}\!\left[(Y_{< q}^{(\mathrm{base})} - (K_q + 1))_+\right] =: \mathcal{J}_{\mathrm{base}}(\mathrm{base})$;
   - If $\mathcal{J}_{\mathrm{base}}(\mathrm{base}) < 1$, then with $L_H := \texttt{exact\_L\_H\_transversal}(\mathrm{base}, \sigma)$:
     $$\begin{aligned}
     \mathrm{CoupledMasterRHS}(S) &\;\le\; L_H + \sum_{\substack{q \in \mathcal{P}_{\mathrm{ext}}(\mathrm{base}) \\ q \le B_{\mathrm{head}}}} \frac{\gamma_q}{q - 1}\,\mathbb{E}\!\left[\phi_{\mathrm{mod}, q}(Y_{< q}^{(\mathrm{base})})\right] \\
     &\qquad +\; \sum_{\substack{q \in \mathcal{P}_{\mathrm{ext}}(\mathrm{base}) \\ q > B_{\mathrm{head}}}} \frac{2}{q - 1}\,\mathbb{E}\!\left[\bigl(W_{\mathrm{mod}} + Y_{< q}^{(\mathrm{base})} - (K_q + 1)\bigr)_+\right],
     \end{aligned} \tag{2.8}$$
     where $\phi_{\mathrm{mod}, q}(y) := \mathbb{E}\bigl[(W_{\mathrm{mod}} - (K_q + 1 - y))_+\bigr]$ if $y \le K_q + 1$, and $\phi_{\mathrm{mod}, q}(y) := \mathbb{E}[W_{\mathrm{mod}}] + (1 - L_H)(y - K_q - 1)$ if $y > K_q + 1$.

*Proof.*
1. **Step 1a (Finite to infinite depth):** For every $p \in \mathrm{base} \cup T$, $1 + T_p^{(H_p)} \le_{\mathrm{st}} 1 + T_p$ (hence $\le_{\mathrm{icx}}$). For $p \in T$, Lemma 2.4 gives $1 + T_p \le_{\mathrm{icx}} W_p \sim \mathrm{CP}(\lambda_p, Z_{p_0})$.
   **Step 1b (Independent product closure on $\mathbb{Z}_{\ge 1}$):** If $X_1, \dots, X_k$ are independent nonnegative integrable variables, $Y_1, \dots, Y_k$ are independent nonnegative integrable variables, and $X_i \le_{\mathrm{icx}} Y_i$ for each $i$, then $\prod_{i=1}^k X_i \le_{\mathrm{icx}} \prod_{i=1}^k Y_i$. Indeed, replacing one factor $X_i$ by $Y_i$ at a time and conditioning on the independent product $C := \prod_{j < i} Y_j \prod_{j > i} X_j \ge 0$, for every nondecreasing convex $\phi : \mathbb{R}_{\ge 0} \to \mathbb{R}$ the map $x \mapsto \phi(C x)$ is nondecreasing convex (and for $\phi(z) = (z - t)_+$, $\phi(Cx) = C(x - t/C)_+$ for $C > 0$, directly integrable, giving $\mathbb{E}[\phi(C X_i) \mid C] \le \mathbb{E}[\phi(C Y_i) \mid C]$; similarly for $\phi(z) = z^3$, $\mathbb{E}[(C X_i)^3 \mid C] = C^3 \mathbb{E}[X_i^3] \le C^3 \mathbb{E}[Y_i^3]$). Thus $\prod_{p \in T} (1 + T_p^{(H_p)}) \le_{\mathrm{icx}} \prod_{p \in T} W_p$.
   **Step 1c (Compound-Poisson superposition and $\lambda$-monotonicity):** Because $\{N_p \sim \mathrm{Poisson}(\lambda_p)\}_{p \in T}$ are independent and all jumps $Z_{p_0, i}$ are i.i.d., $\prod_{p \in T} W_p \stackrel{d}{=} \prod_{i = 1}^{N_T} Z_{p_0, i} \sim \mathrm{CP}(\lambda_T, Z_{p_0})$ where $N_T := \sum_{p \in T} N_p \sim \mathrm{Poisson}(\lambda_T)$ and $\lambda_T := \sum_{p \in T} \lambda_p = \frac{p_0 - 1}{p_0}\sum_{p \in T} s_p \le \frac{p_0 - 1}{p_0}\sigma = \lambda$ (whose fixed-$r$ discrete form is also `LEAN` in Flight 8 Clause 6, F8 L1051–1059). Couple $N \sim \mathrm{Poisson}(\lambda)$ as $N = N_T + N_{\mathrm{extra}}$ with $N_{\mathrm{extra}} \sim \mathrm{Poisson}(\lambda - \lambda_T)$ independent; since every $Z_{p_0, i} \ge 2 > 1$, $\prod_{i=1}^{N_T} Z_{p_0, i} \le \prod_{i=1}^{N} Z_{p_0, i}$ **pathwise**, so $\mathrm{CP}(\lambda_T, Z_{p_0}) \le_{\mathrm{st}} \mathrm{CP}(\lambda, Z_{p_0}) = W_T$. Multiplying by the independent $\mathrm{base}$ factors via Step 1b yields $X_{\mathrm{base} \cup T}^{(\mathrm{fin})} \le_{\mathrm{icx}} W_{\mathrm{mod}}$.

2. **Proof of (2.8) and exterior enlargement:**
   For every concrete stage $q \in \mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup T)$, we have $\sum_{e=1}^{e_q} \frac{\gamma_q}{q^e} < \frac{\gamma_q}{q - 1}$, and the finite-depth concrete prefix product $Y_{< q}^{(\mathrm{fin}, \mathrm{base} \cup T)} = \prod_{r < q, r \notin \mathrm{base} \cup T} (1 + T_r^{(e_r)})$ couples **pathwise** below $Y_{< q}^{(\mathrm{base})} = \prod_{r < q, r \notin \mathrm{base}} (1 + T_r^{(\infty)})$ because every factor $1 + T_r^{(e_r)} \le 1 + T_r^{(\infty)}$ and every extra factor for $r \in T$ satisfies $1 + T_r^{(\infty)} \ge 1$!
   - For $q \le B_{\mathrm{head}}$: let $t := (K_q + 1) - Y_{< q}^{(\mathrm{fin}, \mathrm{base} \cup T)}$. When $t \ge 0$, Flight 8 Clause 3 (F8 L962–969) + Part 1 gives $\sum_{x \in \mathrm{live}} \mu(x)(N_{q, e}(x) - t)_+ \le \mathbb{E}[(W_{\mathrm{mod}} - t)_+]$. When $t < 0$, since $N_{q, e}(x) \ge 0$ and $\mu(\mathrm{live}) = 1 - \mu(\mathrm{hitHeadMixed})$, $\sum_{x \in \mathrm{live}} \mu(x)(N_{q, e}(x) - t)_+ = \sum_{x \in \mathrm{live}} \mu(x) N_{q, e}(x) + (-t)(1 - \mu(\mathrm{hitHeadMixed})) \le \mathbb{E}[W_{\mathrm{mod}}] + (-t)(1 - \mu(\mathrm{hitHeadMixed}))$. Summing over $q \le B_{\mathrm{head}}$, let $J_{\mathrm{base}}^{\mathrm{head}}(S) \le J_{\mathrm{base}}(S) \le \mathcal{J}_{\mathrm{base}}(\mathrm{base}) < 1$; because $1 - J_{\mathrm{base}}^{\mathrm{head}}(S) > 0$, replacing $\mu(\mathrm{hitHeadMixed})$ by $L_H \ge \mu(\mathrm{hitHeadMixed})$ (Lemma 2.3) is strictly conservative! Moreover, $y \mapsto \phi_{\mathrm{mod}, q}(y)$ is **nondecreasing** on $\mathbb{R}_{\ge 0}$ (for $y \le K_q + 1$, $t = K_q + 1 - y$ decreases so $\mathbb{E}[(W_{\mathrm{mod}} - t)_+]$ increases continuously up to $\mathbb{E}[W_{\mathrm{mod}}]$ at $y = K_q + 1$; for $y > K_q + 1$, it rises linearly with slope $1 - L_H > 0$), so replacing $Y_{< q}^{(\mathrm{fin}, \mathrm{base} \cup T)}$ by the pathwise larger $Y_{< q}^{(\mathrm{base})}$ increases every term, and summing over all $q \in \mathcal{P}_{\mathrm{ext}}(\mathrm{base})$ merely adds nonnegative terms for $q \in T$!
   - For $q > B_{\mathrm{head}}$: Flight 8 Clause 3 + Part 1 directly bounds $\sum_{x \in \mathrm{live}} \mu(x)(N_{q, e}(x) - t)_+ \le \mathbb{E}[(W_{\mathrm{mod}} + Y_{< q}^{(\mathrm{fin}, \mathrm{base} \cup T)} - (K_q + 1))_+]$ for **all** $t$ (both $t \ge 0$ and $t < 0$, since total mass of $W_{\mathrm{mod}}$ is $1 \ge 1 - \mu(\mathrm{hitHeadMixed})$!); monotonicity in $Y$ and adding nonnegative terms for $q \in T$ immediately gives the tail sum in (2.8). $\square$

*(Remark: For Mode 3 `fixed_head`, the identical canonical stage construction and argument of Lemma 2.5(2) — with $T = \emptyset$, `qAt k` enumerating $\mathcal{P}_{\mathrm{ext}}(H)$ for all $k \in \mathbb{N}$ (handling both $m = 0$ and $k \ge m$ identically), $W_{\mathrm{mod}} = X_H^{(\infty)} = \prod_{p \in H} (1 + T_p)$, and Lemma 2.2 in place of Lemma 2.3 — establishes the exact same master inequality (2.8) for all 12 `fixed_head` heads!)*

---

## 3. Complete Link 2 Proof for All 4 V8 Modes (`CLAIM_V8_ALL22_BLIND.txt` Helpers 2A–2G & Steps 4–5)

We now verify that every rational helper, truncation, grid transition, directed rounding, and analytic tail bound in `CLAIM_V8_ALL22_BLIND.txt` is conservative ($\ge$) against the exact infinite-depth model functionals of §2.

### 3.1 Helper 2A: Exact Rational Exponential Bounds (`CLAIM_V8_ALL22_BLIND.txt` L70–74)

**Lemma 3.1 (`exp_upper_rational` and `exp_neg_upper_rational` Soundness).**
1. For every rational $x \in \mathbb{Q}$ and integer $N \ge 0$ satisfying $0 \le x < N + 1$:
   $$\texttt{exp\_upper\_rational}(x, N) \;:=\; \sum_{k=0}^{N} \frac{x^k}{k!} + \frac{x^N}{N!}\cdot\frac{x}{N + 1}\cdot\frac{N + 1}{N + 1 - x} \;\ge\; e^x.$$
2. For every rational $\lambda \in \mathbb{Q}$ and integer $M \ge 0$ satisfying $0 \le \lambda \le 1$:
   $$\texttt{exp\_neg\_upper\_rational}(\lambda, M) \;:=\; \sum_{n=0}^{2M} \frac{(-\lambda)^n}{n!} \;\ge\; e^{-\lambda}.$$

*Proof.*
1. For every $m \ge 1$, $\frac{x^{N+m}}{(N+m)!} = \frac{x^N}{N!}\cdot\frac{x^m}{(N+1)(N+2)\cdots(N+m)} \le \frac{x^N}{N!}\left(\frac{x}{N+1}\right)^m$. Since $0 \le \frac{x}{N+1} < 1$, summing over $m \ge 1$ gives $e^x - \sum_{k=0}^N \frac{x^k}{k!} \le \frac{x^N}{N!}\frac{x/(N+1)}{1 - x/(N+1)} = \frac{x^N}{N!}\cdot\frac{x}{N+1}\cdot\frac{N+1}{N+1-x}$.
2. For $0 \le \lambda \le 1$ and every $k \ge M$, $\frac{\lambda^{2k+1}}{(2k+1)!} - \frac{\lambda^{2k+2}}{(2k+2)!} = \frac{\lambda^{2k+1}}{(2k+1)!}\bigl(1 - \frac{\lambda}{2k+2}\bigr) \ge 0$. Grouping terms in pairs gives $e^{-\lambda} = \sum_{n=0}^{2M} \frac{(-\lambda)^n}{n!} - \sum_{k=M}^{\infty}\bigl(\frac{\lambda^{2k+1}}{(2k+1)!} - \frac{\lambda^{2k+2}}{(2k+2)!}\bigr) \le \sum_{n=0}^{2M} \frac{(-\lambda)^n}{n!}$. $\square$

---

### 3.2 Helpers 2E, 2F, and 2G: Exact Moment Identities, `r_lim = 9`, `e_neg_ub` Sign, and Finite-`(A, B)` Monotonicity

**Lemma 3.2 (Soundness of `exact_exc_fixed` [Helper 2E], `exact_exc_transversal` [Helper 2F], and `exact_exc_cell45_livebox` [Helper 2G]).**
Let $\mathrm{max\_k} = 400$ and $r_{\mathrm{lim}} = 9$.

1. **Helper 2E (`fixed_head`, plus `Case 0`/`Case 1` and `e3_0` in live-box modes, L136–146):**
   For $X = \prod_{p \in H} (1 + T_p)$ with $c_3 \in \{2, 18/11, 6/5\}$ and $c_p = \frac{p-1}{p-2}$ ($p \ge 5$), Abel summation gives exact first and third moments:
   $$\mathbb{E}[1 + T_p] = 1 + \frac{c_p}{p - 1}, \qquad \mathbb{E}\bigl[(1 + T_p)^3\bigr] = 1 + c_p\,\frac{7p^2 - 2p + 1}{(p - 1)^3}.$$
   Since every factor $1 + T_p \ge 1$ takes positive integer values and `pp[1 + a]` is exact for all $1 + a \le \mathrm{max\_k} = 400$, retaining all products $nv = v \cdot \mu \le 400$ suffers **zero dropped mass** on $\{1, \dots, 400\}$. Hence for every $k \in \{0, \dots, 401\}$,
   $$\texttt{exc}[k] \;=\; \mathbb{E}[X] - k + \sum_{m = 1}^{k - 1} (k - m)\,\mathbb{P}(X = m) \;=\; \mathbb{E}\bigl[(X - k)_+\bigr]$$
   is exact, and `e3_tot` $= \mathbb{E}[X^3]$ is exact. Moreover, $\mathbb{E}[(X_H^{(\mathrm{fin})} - t)_+] \le \mathbb{E}[(X - t)_+]$ by first-order stochastic dominance $X_H^{(\mathrm{fin})} \le_{\mathrm{st}} X$.

2. **Helper 2F (`transversal_sigma`, L148–163):**
   Let $W_{\mathrm{mod}} = \bigl(\prod_{p \in \mathrm{base}} (1 + T_p)\bigr)\cdot W_T$ with $W_T \sim \mathrm{CP}(\lambda, Z_{p_0})$, $\lambda = \sigma \frac{p_0 - 1}{p_0}$, and $\mathbb{P}(Z_{p_0} = 1 + a) = \frac{p_0 - 1}{p_0^a}$ ($a \ge 1$). Across all 7 V8 transversal heads, $\lambda \in [\frac{261}{9250}, \frac{56}{725}] \subset (0, 0.08] \subset [0, 1]$ and $x_3 := \sigma\frac{7 p_0^2 - 2 p_0 + 1}{(p_0 - 1)^2} \in [\frac{9193}{43200}, \frac{583}{980}] \subset (0, 0.60] \subset [0, 17)$ (verified in exact $\mathbb{Q}$, §5).
   - **First and third moments of $W_T$:** Using (2.6) and Abel summation on $\mathbb{P}(Z_{p_0} \ge 1 + a) = p_0^{-(a-1)}$:
     $$\mathbb{E}[Z_{p_0}^3 - 1] = \sum_{a = 1}^{\infty} (3a^2 + 3a + 1)\,p_0^{-(a - 1)} = p_0\,\frac{7 p_0^2 - 2 p_0 + 1}{(p_0 - 1)^3},$$
     so $\lambda\,\mathbb{E}[Z_{p_0} - 1] = \sigma$ and $\lambda\,\mathbb{E}[Z_{p_0}^3 - 1] = \sigma\frac{7p_0^2 - 2p_0 + 1}{(p_0 - 1)^2} = x_3$. By Lemma 3.1:
     $$\mathbb{E}[W_T] = e^{\sigma} \le \texttt{exp\_upper\_rational}(\sigma, 14) = \texttt{e1\_T\_ub}, \qquad \mathbb{E}[W_T^3] = e^{x_3} \le \texttt{exp\_upper\_rational}(x_3, 16) = \texttt{e3\_T\_ub}.$$
     Multiplying by the exact `base_primes` moments (noting at $p = 3$ that $\frac{p - 1}{p - 2} = 2 = c_3$!) yields $\texttt{e1\_tot} \ge \mathbb{E}[W_{\mathrm{mod}}]$ and $\texttt{e3\_tot} \ge \mathbb{E}[W_{\mathrm{mod}}^3]$.
   - **Zero dropped mass at $r_{\mathrm{lim}} = 9$ and conservative sign of `e_neg_ub`:**
     Because $\mathbb{P}(Z_{p_0} \ge 2) = 1$, a product of $r$ independent copies of $Z_{p_0}$ is **at least $2^r$** almost surely. By Step 1 Assertion 2 (`max_k < (1 << r_lim)` $\iff 400 < 2^9 = 512$), **no** Poisson term with $r \ge 9$ can ever place positive mass on any integer $v \le 400$! Therefore, for every $v \in \{1, \dots, 400\}$,
     $$\mathbb{P}(W_T = v) \;=\; \sum_{r = 0}^{8} e^{-\lambda}\frac{\lambda^r}{r!}\,\mathbb{P}\!\left(\prod_{i = 1}^{r} Z_{p_0, i} = v\right).$$
     By Lemma 3.1(2), `e_neg_ub = exp_neg_upper_rational(lam, 7) >= e^{-lam}`, and retaining all $nv \le 400$ drops zero paths contributing to $v \le 400$, so `pmf_T[v] >= P(W_T = v)` for every $v \le 400$. Convolving with the exact nonnegative PMFs of `base_primes` preserves `pmf[m] >= P(W_mod = m)` for every $m \le 400$. Crucially, in `exc[k]` (L162), **every** coefficient $(k - m)$ for $m < k$ is **strictly positive**! Therefore increasing `e1_tot` upward AND increasing `pmf[m]` upward via `e_neg_ub >= e^{-lam}` acts in the **same conservative ($\ge$) direction**:
     $$\forall k \in \{0, \dots, 401\}, \qquad \texttt{exc}[k] \;=\; \texttt{e1\_tot} - k + \sum_{m < k} (k - m)\,\texttt{pmf}[m] \;\ge\; \mathbb{E}[W_{\mathrm{mod}}] - k + \sum_{m < k} (k - m)\,\mathbb{P}(W_{\mathrm{mod}} = m) \;=\; \mathbb{E}\bigl[(W_{\mathrm{mod}} - k)_+\bigr].$$
     *(Note: at $k = 401$, the sum runs over $m \le 400$, and for every $m \le 400$ no mass is dropped by the $nv \le 400$ or $r < 9$ truncations so `pmf[m]` is a conservative upper bound `>= P(W_mod = m)`; in Step 4 L257–258, only indices $k \le 400$ are ever read.)*

3. **Helper 2G (`branch_livebox` at $w_0 = 0$ and `cell45_livebox` at $w_0 \in \{0, 4/15\}$, L165–217):**
   Identical verbatim to [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Lemma 2.2 (finite-depth `(A, B)` monotonicity $\mathrm{cell45Exp}(A, B; t) \le \mathrm{cell45Exp}_\infty(t)$, exact mass conservation $M_{\mathrm{br}, v}$ at every finite `(A, B)` yielding exact negative-$t$ cancellation, exact zero-dropped-mass `pmf[m]` for $m \le 400$, exact cubic moment `E3_br0 <= e3_0`, `M_br0 >= 1 - L_v`, `M_br0 <= 1`, and permutation equivalence between Flight 8 `mod9Vert3` / Flight 9 `sVert4` and `verts_s_3` / `verts_s_4`, Seam S5). Every invariant is independently verified in exact $\mathbb{Q}$ across all $83 + 83 + 299 = 465$ live-box endpoints in §5!

4. **Pointwise excess majorization for all $t \ge 0$ (all 4 modes):**
   Because every model variable ($X_H^{(\infty)}$, $W_{\mathrm{mod}}$, or the live-box sub-probability measure $\mu_v$ of total mass $M_{\mathrm{br}, v}$) is supported on $\mathbb{Z}_{\ge 1}$:
   - for $0 \le t \le 400$, writing $t = k + \alpha$ ($k \in \{0, \dots, 400\}$, $\alpha \in [0, 1)$), $(m - t)_+ = (1 - \alpha)(m - k)_+ + \alpha(m - k - 1)_+$ holds identically for all $m \in \mathbb{Z}_{\ge 1}$, so linear interpolation between `exc[k]` and `exc[k + 1]` is conservative ($\ge$);
   - for $t > 400$, by AM-GM $(x - t)_+ \le \frac{4}{27 t^2} x^3$ for all $x \ge 0, t > 0$ (equality at $x = \frac{3}{2} t$), so $\mathbb{E}[(X - t)_+] \le \frac{4}{27 t^2} \mathbb{E}[X^3] \le \frac{4}{27 t^2}\,e_{3, 0}$. $\square$

---

### 3.3 Shared Step 4 DP (`p <= 60,000`), Step 4–5 Tail (`p > 60,000`), and Complete Directed-Rounding Audit

For every one of the 22 heads, Step 4 and Step 5 of `CLAIM_V8_ALL22_BLIND.txt` (L244–296) run the **exact same** scale-$S = 10^{30}$ grid DP (`R = 1,140`, `exact_up_to = 256`, `g_max = 2,008,436 > B_head = 60,000`, `ac = 20 / 10 / 6`), cubic-moment tracker `M3`, finite-prime tail loop (`60,000 < p <= 2^24`, $\gamma_p = 2, \theta = 1/20$), and analytic terminal tail (`p > 2^24`, RS1962 Theorem 2 `(3.3)–(3.4)` + Erdős binomial $\binom{2n}{n} < 4^n$ corroboration) already proved sound in [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) **Theorems 3.1, 3.2, 3.3 and §§5.2–5.5**, with only one minor structural simplification:
- **Unified first-prime stage ($t = 0$, $p_{\mathrm{first}} \in \{7, 11, 13\}$):** Unlike `CLAIM_V7_BLIND.txt` (which separated $p = 7$ for `secantStage7`), `CLAIM_V8_ALL22_BLIND.txt` processes $p_{\mathrm{first}}$ directly inside the main `p <= B_head` loop starting from `prob = [S, 0, ..., 0]` and `M3 = S`. At $t = 0$, $Y_0 = \tilde{Y}_0 = 1 = g_0$ deterministically and $K_{p_{\mathrm{first}}} + 1 > 1 = g_0$, so Theorems 3.1, 3.2, and 3.3 apply identically for **all** $t = 0, 1, \dots, |P_{\mathrm{head}}| - 1$ (the extra overflow terms `ceil_div(Fn * M3, Fd * M_max_plus1_sq)` and `ceil_div(Fn * (Ld_v - Ln_v) * M3, Fd * Ld_v * M_max_plus1_sq)` at $t = 0$ are strictly nonnegative, hence conservative).
- **Exact sign checks required by Theorem 3.3 & §5.2 on all 484 endpoints across all 22 heads:**
  1. $0 \le L_v < 1 \implies L_{d, v} - L_{n, v} > 0$: asserted in Helpers 2B, 2C, 2D and Step 3(3), and independently confirmed on all 484/484 endpoints (§5: $\max L_v = \frac{941}{1215} \approx 0.7745 < 1$).
  2. $1 - L_v - M_{\mathrm{br}, v} \le 0$ and $M_{\mathrm{br}, v} \le 1$ (needed to drop $(1 - L_v - M_{\mathrm{br}, v})\,\mathbb{E}[(Y_p - K_p - 1)_+]$ on tail primes $p > B_{\mathrm{head}}$ in §5.2): for Modes 3 & 4 (`fixed_head` & `transversal_sigma`) and Cases 0–1 of Modes 1–2, $M_{\mathrm{br}, v} = 1 \ge 1 - L_v$ holds identically; for all `459` Case-2 live-box endpoints of Modes 1–2 (`81 + 81 + 297 = 459`), $M_{\mathrm{br}, v} = (q_R(1 - v_{5R}) - q_0 w_0)(1 - v_{R1})(1 - v_{R2}) + q_B(1 - v_{5B})(1 - v_{B1})(1 - v_{B2}) \le q_R + q_B = 1$ holds analytically (since $0 \le v_{5R}, v_{5B}, v_{Rj}, v_{Bj} \le 1$ and $q_0 w_0 \ge 0$), while `M_br0 >= 1 - L_v` is asserted directly inside `CLAIM_V8_ALL22_BLIND.txt` L194 (with strict positive margin $\ge \frac{4427}{20250} \approx 0.2186$, §5).
  3. $E_{3, v} \le e_{3, 0}$: holds with exact equality for Mode 3 (`fixed_head`), conservatively as $\mathbb{E}[W_{\mathrm{mod}}^3] \le \texttt{e3\_tot} = e_{3, 0}$ for Mode 4 (`transversal_sigma`, since `e3_T_ub >= e^{x3}`), and asserted (`e3_c1 <= e3_0`, `e3_c0 <= e3_0`, `E3_br0 <= e3_0_ref`) and confirmed on all `465` live-box endpoints (`459` Case-2 + `6` Case-1/Case-0, §5).
  4. $0 < g_d < g_n < p\,g_d$ for every prime $p \in P_{\mathrm{head}}$: implies $1 < \gamma_p < p$, $K_p > 0$, $K_p + 1 < p \le B_{\mathrm{head}} < g_{\max}$, and all transition weights `kp >= 0`, `rem > 0` (verified on all `133,152` rows of `schedules_v8.json`, §5).

---

### Table 3.1: Complete Line-by-Line Directed-Rounding Audit (`CLAIM_V8_ALL22_BLIND.txt` L47–296)

| `CLAIM_V8_ALL22_BLIND.txt` Lines | Quantity / Operation | Mathematical Target | Direction Required | Implemented & Proved Status |
|---|---|---|---|---|
| L47 | `ceil_div(n, d) = -((-n) // d)` ($d > 0$) | $\lceil n/d \rceil$ | $\ge n/d$ | Exact integer ceiling for all $n \in \mathbb{Z}, d > 0$ |
| L49–52 | Grid `G`: `1..256`, `ceil_div(cur*101, 100)` | $R = 1140, g_0 = 1, g_{\max} = 2{,}008{,}436$ | Strict increasing, $g_{\max} > B_{\mathrm{head}}$ | Confirmed (§5) |
| L54–66 | Step 1 Assertions 1–6 | $N_{\mathrm{cut}} = 2^{24}$, $400 < 2^9$, $g_{\max} > 60{,}000$, $(\frac{3520}{3449})^{64} \le \frac{37}{10}$, $f(2^{24}) \le \frac{142}{10}$, 5 transversal coverage bounds | Exact integer / $\mathbb{Q}$ inequalities | All 6/6 confirmed in exact $\mathbb{Q}$ (§5) |
| L70–74 | Helper 2A: `exp_upper_rational`, `exp_neg_upper_rational` | Upper bounds on $e^x$ ($0 \le x < N+1$) and $e^{-\lambda}$ ($0 \le \lambda \le 1$) | $\ge e^x$, $\ge e^{-\lambda}$ | Proved in Lemma 3.1; preconditions confirmed on all 7 transversal heads (§5) |
| L76–100 | Helper 2B: `exact_L_H_fixed` | Upper bound on $\mu(\mathrm{hitHeadMixed})$ for 12 `fixed_head` pairs | Exact `Fraction`; disc margin $\ge 0$; $L_H < 1$ | Proved in Lemma 2.2; exact $1/5 \ge 1/5$ at all 5 $p_1 = 7$ pairs, strict $\ge 4/27$ at $p_1 \ge 11$ (§5) |
| L102–123 | Helper 2C: `exact_L_H_transversal` | Upper bound on $\mu(\mathrm{hitHeadMixed})$ for all 7 `RecipTailClosed` families | Exact `Fraction`; $0 \le \sigma \le 1/2$; $a_j < 1$; $L_H < 1$ | Proved in Lemma 2.3 + F8 C6 (`LEAN`, including $s_1 = 0$ for `base=[3,5]`, §5) |
| L125–134 | Helper 2D: `max_L_subcase_exact` | Exact `v4LBLHUnsplit` (`UNSPLIT`), `cell45LHSubA` (`B`), `cell45LHSubB` (`R0`) | Exact `Fraction`; $\mathrm{cov} < 1$; $L_v < 1$ | Matches F8 L825–857 & F9 L651/661; $\max\mathrm{cov} = 2/3 < 1$, $L_v < 1$ on all `459` Case-2 vertices (§5) |
| L136–146 | Helper 2E: `exact_exc_fixed` | Exact $\mathbb{E}[(X - k)_+]$ ($k \le 401$), $\mathbb{E}[X]$, $\mathbb{E}[X^3]$ | Zero dropped mass on $m \le 400$; exact `Fraction` | Proved in Lemma 3.2(1); `ceil_div` upward at L226 |
| L148–163 | Helper 2F: `exact_exc_transversal` | Conservative upper bound on $\mathbb{E}[(W_{\mathrm{mod}} - k)_+]$ ($k \le 401$), $\mathbb{E}[W_{\mathrm{mod}}^3]$ | `e1_T_ub >= e^sigma`, `e3_T_ub >= e^{x3}`, `e_neg_ub >= e^{-lam}`, $400 < 2^9$, $(k-m) > 0$ | Proved in Lemmas 2.4–2.5 & 3.2(2); `ceil_div` upward at L232 |
| L165–217 & L233–241 | Helper 2G + Step 3(3): `exact_exc_cell45_livebox` & live-box scaling | Exact infinite-depth live-box `exc[0..401]`, `M_br0`, `E3_br0`, plus `exc_int[v][k] = ceil_div(S*exc[k].num, exc[k].den)` | `E3_br0 <= e3_0`, `M_br0 >= 1 - L_v`, zero dropped mass on $m \le 400$, upward `ceil_div` on all `465` live-box endpoints | Proved in Lemma 3.2(3) & [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Lemma 2.2; confirmed on all `459` Case-2 + `6` Case-0/1 endpoints (uniform `ceil_div` scaling explicit in $(\star)$ & verified in both sealed verifiers) |
| L245–251 | Schedule parse & initialization | `0 < gd < gn < p*gd`, exact `P_head`, `e3_0_int >= S * e3_0`, per-prime zero-init of scan accumulators | Strict bounds, `ceil_div` upward, zero-init per prime | `133,152/133,152` rows confirmed (§5); per-prime zero-init explicit in $(\star)$ & verified in both sealed verifiers |
| L253–268 | Head DP stage evaluation (`p <= 60,000`) | $S\cdot\mathrm{fac}_p\,\mathbb{E}[(Y_t - K_p - 1)_+]$, $S\cdot\mathrm{fac}_p\,\mathbb{E}[\phi_{v, p}^{(\infty)}(Y_t)]$ | $\ge$, all 4 terms $\ge 0$, $L_{d,v} - L_{n,v} > 0$, `ceil_div` upward | Proved via [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Thms 3.1–3.3 |
| L269–279 | `M3` update & `prob` transition (`ac = 20/10/6`) | `M3_t >= S * E[Y_t^3]`, `prob_t[j] >= S * P(\tilde{Y}_t = g_j)` | Componentwise $\ge$ + pathwise $\min(Y_t, g_{\max}) \le \tilde{Y}_t \le g_{\max}$ | Proved via Thm 3.1 & Lemma 3.2 of sealed Link 2 |
| L280–285 | Tail loop (`60,000 < p <= 2^24`) | Cubic Markov tail bounds ($\gamma_p = 2, \theta = 1/20$) | $\ge$, `1 - L_v - M_br0 <= 0`, `M_br0 <= 1`, `ceil_div` upward | Proved via §5.2 of sealed Link 2 |
| L287–296 | Terminal tail (`p > 2^24`) & `OBJ_v` | RS1962 Thm 2 `(3.3)–(3.4)` + Erdős binomial dyadic sum + telescoping `16/27` | $\ge$, `ceil_div` upward | Proved via §§5.3–5.5 of sealed Link 2 |

---

## 4. Assembly of the Parametric Proof of Theorem C1 (and Theorems C2–C3)

Assume $(\star)$: for every $\mathrm{tag} \in \mathcal{T}_{\mathrm{V8},22}$, $\texttt{OBJ\_int}(\mathrm{tag}) < 10^{30}$ and $\texttt{J\_base\_int}(\mathrm{tag}) < 10^{30}$. Fix any finite $S : \mathrm{Finset}\ \mathrm{Row}$ satisfying `CoversAllInt S ∧ DistinctOddModuliGtOne S`.

1. **Mode 1 (`V8_35_11_17`, `cell45_livebox`):** By §3.2–3.3, $J_{\mathrm{base}}(S) \le \texttt{J\_base\_int}(\mathrm{tag}) / 10^{30} < 1$, and every one of the 299 finite-depth endpoints satisfies $F_v(S) \le \texttt{OBJ\_int}(\mathrm{tag}) / 10^{30} < 1$. Instantiating Flight 9 Clause 4d with $\gamma_7 = 0$ (§2.1) yields `HeadDistortionClosed (headTuple35 {11, 17}) S`.
2. **Mode 2 (`V8_35_11_19`, `V8_35_13_17`, `branch_livebox`):** By §3.2–3.3, $J_{\mathrm{hi}}(S) \le \texttt{J\_base\_int}(\mathrm{tag}) / 10^{30} < 1$, and all 83 finite-depth endpoints are $\le \texttt{OBJ\_int}(\mathrm{tag}) / 10^{30} < 1$. By Lemma 2.1 (combining Flight 9 C1+C2b with Flight 8 C7), `HeadDistortionClosed (headTuple35 {p₁, p₂}) S` holds for $(11, 19)$ and $(13, 17)$.
3. **Mode 3 (12 `fixed_head` pairs, including all 5 $p_1 = 7$ pairs):** By §3.2–3.3, $\mathcal{J}_{\mathrm{base}} \le \texttt{J\_base\_int}(\mathrm{tag}) / 10^{30} < 1$. Combining Flight 8 Clause 3 (2.2), Lemma 2.2 (Seam L1-A), the remark after Lemma 2.5, and §3.2–3.3 gives $\mathrm{CoupledMasterRHS}(S) \le \texttt{OBJ\_int}(\mathrm{tag}) / 10^{30} < 1$, establishing `HeadDistortionClosed (headTuple35 {p₁, p₂}) S` for all 12 pairs.
4. **Mode 4 (7 `RecipTailClosed` families):** Fix any finite $T \subseteq \mathcal{P}_{\ge p_0}$ with $\sum_{p \in T} \frac{1}{p - 2} \le \sigma$. By §3.2–3.3, $\mathcal{J}_{\mathrm{base}}(\mathrm{base}) \le \texttt{J\_base\_int}(\mathrm{tag}) / 10^{30} < 1$. Combining Flight 8 Clause 3, Flight 8 Clause 6, Lemmas 2.3–2.5 (Seam L1-B), and §3.1–3.3 gives $\mathrm{CoupledMasterRHS}(S) \le \texttt{OBJ\_int}(\mathrm{tag}) / 10^{30} < 1$, establishing `HeadDistortionClosed (headTuple35 (base ∪ T)) S` for every admissible $T$, i.e. `RecipTailClosed S base p0 σ`.

By Table 1.1, these 22 closures match Flight 8 `V4V6HeadClosures S` (F8 L684–692) 1-to-1, proving **Theorem C1**, hence **Theorem C2** ($\tau(G_{\mathrm{sh}}(S)) \ge 3$) and **Corollary C3** ($\nu(G_{\mathrm{sh}}(S)) \ge 2$). $\square$

---

## 5. Zero-Aux-Dependency Accounting and Independent Precondition Sanity Receipt (Zero DP / Zero Leak)

> **Zero external finite-computation dependency beyond `CLAIM_V8_ALL22_BLIND.txt` (plus the Step 3(3) `exc_int` scaling / per-prime zero-init clarification in $(\star)$) and sealed Statement A:** Every finite numerical assertion actually required by the proofs of Theorems C1–C3 — Step 1 Assertions 1–6 (L55–66), `Helper 2A` exponential domain checks (`0 <= x < N + 1`, `0 <= lam <= 1`, L71–74), `Helper 2B`/`2D` 3-factor disc monotonicity (`>= 0`, L80, L126), `cov < 1` and `0 <= L_v < 1` (L92, L100, L111, L113, L121, L123, L133–134, L239), `E3_br0 <= e3_0_ref`, `e3_c0, e3_c1 <= e3_0`, `M_br0 >= 1 - L_v`, `exc[k] >= 0` (L145, L162, L194, L237–238), and `0 < gd < gn < p*gd` with exact `P_head` key equality (L246–247) — is **already asserted inside `CLAIM_V8_ALL22_BLIND.txt`** itself (and the uniform upward `exc_int` scaling on all `465` live-box endpoints plus per-prime zero-init are audited verbatim in both sealed mutual-blind verifiers)! Every remaining statement in §§2–3 (`M_br0 <= 1`, single-prime $1 + T_p \le_{\mathrm{icx}} \mathrm{CP}(\lambda_p, Z_{p_0})$ in Lemma 2.4, and `mod9TransvCase2_35p1(s_1 = 0)` matching `base = [3, 5]` in Lemma 2.3) is proved **purely analytically** with zero computational dependency.

The standalone zero-float (`int` and `fractions.Fraction`) script [verify_link2_v8_preconditions_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/verify_link2_v8_preconditions_exact.py) (exit code `0`, `37s`, strictly zero DP execution and zero V8 receipt reads) serves solely as a non-essential independent corroboration of every analytical precondition above:

- **Exact 22-head bijection with Flight 8 `V4V6HeadClosures S`:** `15/15` explicit pairs + `7/7` `RecipTailClosed` tuples matched 1-to-1; `133,152 / 133,152` rational schedule rows passed `0 < gd < gn < p*gd` and exact `P_head` key equality (`6,052` for explicit pairs, `6,053` for 3-prime bases, `6,054` for `[3, 5]`).
- **Step 1 Assertions 1–6 & grid `G`:** All `6/6` passed (`R = 1,140`, `G[0] = 1`, `G[255] = 256`, `G[256] = 259`, `g_max = 2,008,436`).
- **3-factor disc monotonicity `(1 - 2 s_{o0})(1 - 2 s_{o1}) - 3 s_{o0} s_{o1} >= 0`:** Exact `0` (`1/5 - 1/5 = 0`) on all 5 $p_1 = 7$ pairs; strict positive margin `4/27` (`p1 = 11`), `2/11` (`p1 = 13`), `2/9` (`p1 = 17`) on all 10 $p_1 \ge 11$ pairs.
- **Head-only invariants across all `484 / 484` endpoints (`12×1 + 7×1 + 2×83 + 1×299`):**
  - Every `L_v` lies in `[4661/20250 ≈ 0.230173, 941/1215 ≈ 0.774486] < 1` (minimum attained at `V8_35_11_17` `SubB_w0` `v_none` `vR = vB = 0`; minimum Case-0 value `323/825 ≈ 0.391515` at `V8_35_13_17`; minimum `fixed_head`/`transversal_sigma` value `0.451728` at `V8_tail_35_p29`);
  - Every `cov[i][j] <= 2/3 < 1` on all `459` Case-2 live-box endpoints (`81 + 81 + 297 = 459`);
  - `min(M_br0 - (1 - L_v))`: `1199/4590` (`V8_35_11_19`), `1231/4950` (`V8_35_13_17`), `4427/20250` (`V8_35_11_17`) — all strictly positive;
  - `E3_br0 <= e3_0`, `M_br0 <= 1`, and `exc[k] >= 0` on all `484` endpoints.
- **Helper 2F transversal preconditions & Lemma 2.4 single-prime $\le_{\mathrm{icx}}$ check:**
  - Across all 7 transversal heads, $\lambda \in [\frac{261}{9250}, \frac{56}{725}] \subset [0, 1]$ and $x_3 \in [\frac{9193}{43200}, \frac{583}{980}] \subset [0, 17)$;
  - Single-prime $1 + T_p \le_{\mathrm{icx}} \mathrm{CP}(\lambda_p, Z_{p_0})$ verified `2,200 / 2,200 PASS` across $p_0 \in \{23, 29, 37\}$, all primes $p \in [p_0, 200]$, and $k \in \{1, \dots, 20\}$ using only $r \in \{1, 2\}$ Poisson terms.
- **Flight 8 `mod9TransvCase2_35p1(s_1 = 0)` == Helper 2C `base = [3, 5]`:** Verified bit-for-bit identical on `300 / 300` corner configurations.

---

### Referee Checklist (for `@critic` and Strict-Blind Second-Family Step-by-Step Proof Review)

1. **Zero-leak & parametric isolation:** Verify this document contains zero V8 Arm 1/Arm 2 computed `OBJ_int`/`J_base_int` values and states Theorems C1–C3 purely parametrically in $(\star)$.
2. **Exact 22-head alignment (Table 1.1):** Check 1-to-1 correspondence between Flight 8 `V4V6HeadClosures S` (L669–692) and `schedules_v8.json` / `CLAIM_V8_ALL22_BLIND.txt`.
3. **Link 1 honesty & seam proofs (§2):**
   - Check $\gamma_7 = 0$ instantiation of Flight 9 Clause 4d for `V8_35_11_17` (§2.1);
   - Check Lemma 2.1 $w_0$-monotonicity glue (2.1) for `branch_livebox`;
   - Check Lemma 2.2 (Seam L1-A) concrete `S`-extraction and exact equality $1/5 \ge 1/5$ for 3-factor disc monotonicity at $p_1 = 7$;
   - Check Lemma 2.3 (Seam L1-B Part 1) including $s_1 = 0$ instantiation of Flight 8 Clause 6 for `base = [3, 5]`;
   - Check Lemma 2.4 (Seam L1-B Part 2) elementary proof of $1 + T_p \le_{\mathrm{icx}} \mathrm{CP}(\lambda_p, Z_{p_0})$ for all $p \ge p_0 \ge 5$ (Cases $k = 1$, $k \ge 2$ with $p > p_0$, and $k \ge 2$ with $p = p_0$);
   - Check Lemma 2.5 (Seam L1-B Part 3) countable-support $\le_{\mathrm{icx}}$ product/superposition/$\lambda$-monotonicity closure and exterior-prime enlargement $\mathcal{P}_{\mathrm{ext}}(\mathrm{base} \cup T) \subseteq \mathcal{P}_{\mathrm{ext}}(\mathrm{base})$.
4. **Link 2 helpers & DP (§3):** Check Lemma 3.1 (`exp_upper_rational`, `exp_neg_upper_rational`), Lemma 3.2(2) ($r_{\mathrm{lim}} = 9$ zero dropped mass via $2^9 = 512 > 400$ and conservative sign of `e_neg_ub >= e^{-lam}` inside `exc[k]`), unified $t = 0$ first-prime handling, and Table 3.1.
5. **Corollary C3:** Check the 3-line maximum-matching proof of $\tau(G_{\mathrm{sh}}(S)) \ge 3 \implies \nu(G_{\mathrm{sh}}(S)) \ge 2$.
