# Link 2 Bridge Proof: Lean 4 Flights 8–9 to the Mutual-Blind Scale-$10^{30}$ Finite-Model Certificate (`cert_v7_tau3`, $H = \{3, 5, 11, 13\}$)

> **Canonical Proof-Loop Status & Scope (`filed: none`):**
> - **Flight 8 (`F20261205EndToEndCovering`, `E7.end_to_end_covering_to_gsh_closure`):** `LEAN` (Hyper-V Ubuntu Judge 9/9 `PASS`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
> - **Flight 9 (`F20261205CoveringToCell45AndSecant7`, `E7.covering_to_cell45_and_secant7`):** `LEAN` (Hyper-V Ubuntu Judge 9/9 `PASS`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
> - **`cert_v7_tau3/` finite-model evaluation (`V7_TAU3_35_11_13`, scale $S = 10^{30}$):** `CHECKED` (mutual-blind two-family parity between independent OpenAI `gpt-6.2-astra` and zero-context Gemini verifiers: `31/31` computed fields + `6/6` extremal vertices bit-for-bit identical, `16/16` mutations caught, `OBJ_int = 998034104229335431741396364127 < 10^30`, `J_base_int = 38434464942598974059898199667 < 10^30`).
> - **V4 / V6 finite-model certificates (the 22 other heads inside `V4V6HeadClosures S`):** `MEASURED` (explicitly NOT relied on by Statement A; retained as a named hypothesis in Statement B).
> - **Link 2 mathematical bridge (this document) & Statements A / B:** `CLAIMED` (pending internal `@critic` audit and strict-blind second-family mathematical refereeing).
> - **Erdős Problem #7:** `OPEN`.

---

## 0. Sealed Source Artifact Inventory (Live Verified SHA-256)

All Lean signatures cited in this proof are taken verbatim from [FLIGHTS_8_9_EXACT_SIGNATURES.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/FLIGHTS_8_9_EXACT_SIGNATURES.md), extracted read-only from the sealed Lean flights.

| Artifact | Status | Bytes | SHA-256 |
|---|---|---:|---|
| Flight 8 `Target.lean` (`F20261205EndToEndCovering`) | `LEAN` | 72,710 | `cc75c1223d51f3be86a186eb77e0a2218b40cab80ec17c848f2779f33113af05` |
| Flight 8 `Solution.lean` (`F20261205EndToEndCovering`) | `LEAN` | 331,270 | `56bf02fe3ac75ba2f6a80f0ddea81902948bb8030b41f21c59ddbbe48b7de9e0` |
| Flight 9 `Target.lean` (`F20261205CoveringToCell45AndSecant7`) | `LEAN` | 57,276 | `064587d704543d02fd4b2583fd66304da94d1af3018d7d665d811b4b31143dd7` |
| Flight 9 `Solution.lean` (`F20261205CoveringToCell45AndSecant7`) | `LEAN` | 872,880 | `f44b780e879a580ce7e040aab8c404916d7733572752e10d484e95a0aa3e8999` |
| `CLAIM_V7_BLIND.txt` (neutral scale-$10^{30}$ spec) | `CHECKED` | 21,111 | `154fa07baa77bd38a0e476ea14294f7fa32868f4a1873bd6564124d8fbcc4d96` |
| `schedules_v7.json` (rational schedule for $P_{\mathrm{head}}$) | `CHECKED` | 86,990 | `e05cd68cc95e157c9ecfaeaae2ac92e0c05317a2021f5c65a7c48c02b9c53e57` |
| `codex_v7_verifier.py` (Arm 1 blind OpenAI verifier) | `CHECKED` | 29,661 | `f8d1830dcaf98772bc38755931011bfb6b0d3bf3bb24fec6cbaf82c55a2f4554` |
| `codex_v7_receipt.json` (Arm 1 blind receipt) | `CHECKED` | 2,365 | `bd45538ec8c9697f4e5d89285eae97e31ed70e03320a3b4bccc6371041237987` |
| `gemini_blind_v7_verifier.py` (Arm 2 zero-context Gemini verifier) | `CHECKED` | 50,363 | `0b71c11407677d6c4476f2631229dc6c10ed98881cb95f1f92e8f752e0636e55` |
| `gemini_blind_v7_receipt.json` (Arm 2 zero-context Gemini receipt) | `CHECKED` | 8,674 | `81eb4d69f9ad563e2a497dc6980658927934e78234eb8ef88348d2cfc68315ab` |
| `FLIGHTS_8_9_EXACT_SIGNATURES.md` (read-only extract) | reference | 114,654 | `7187c73458c133eeb15fac0db8ea47031b761346f1f84e0e35d35f4c297c6dd1` |

---

## 1. Main Theorems (Separated for Independent Adjudication) and Seam Audit

To allow a mathematical referee to adjudicate the `{11, 13}` exclusion completely independently of the other 22 heads in Flight 8's `V4V6HeadClosures S`, we state two separate theorems with explicit hypotheses.

### Statement A (Fixed-Pair Exclusion for $\{11, 13\}$ — Zero Reliance on `V4V6HeadClosures S`)

**Theorem A (`CLAIMED`, depends ONLY on Flights 8 & 9 [`LEAN`], Link 2 [this proof], and `cert_v7_tau3/` [`CHECKED`]).**
Let $S : \mathrm{Finset}\ \mathrm{Row}$ (`Row := ℤ × ℕ`) satisfy:
1. `CoversAllInt S` ($\forall x \in \mathbb{Z},\ \exists (a, d) \in S,\ d \mid (x - a)$), and
2. `DistinctOddModuliGtOne S` ($\forall c \in S,\ 1 < c.2 \wedge \mathrm{Odd}(c.2)$, and $c_1 \neq c_2 \implies c_1.2 \neq c_2.2$).

Then:
1. **`HeadDistortionClosed (headTuple35 {11, 13}) S`** holds (Flight 8 `Target.lean` L645–653), with explicit upper bound
   $$\mathrm{CoupledMasterRHS}(S) \;\le\; \frac{\texttt{OBJ\_int}}{10^{30}} \;=\; \frac{998{,}034{,}104{,}229{,}335{,}431{,}741{,}396{,}364{,}127}{10^{30}} \;<\; 1.$$
2. Consequently (by Flight 8 Clause 4 `ConcreteGshEquivAndEdgeForcingProp`, L992–999, `LEAN`), $S$ possesses:
   - an exact repeated $\{3, 5, 11, 13\}$-free mixed cofactor $d \in \mathbb{N}$ (`IsExactRepeatedHFreeCofactor {3, 5, 11, 13} S d`, L309–315): $1 < d$, $\gcd(d, 3\cdot 5\cdot 11\cdot 13) = 1$, $\omega(d) \ge 2$, and two distinct moduli $c_1.2 \neq c_2.2$ in $S$ sharing the exact $\{3, 5, 11, 13\}$-free cofactor $d$; and
   - two distinct primes $q_1, q_2 \ge 7$ with $q_1, q_2 \notin \{11, 13\}$ such that `SharedModPrimeEdge S q₁ q₂` holds (L287–289) — equivalently, **$\{11, 13\}$ is not a vertex cover of the shared-modulus prime graph $G_{\mathrm{sh}}(S)$**.

> **Zero-leak scope guarantee for Statement A:** Statement A makes **zero** use of `V4V6HeadClosures S` or any `MEASURED` V4/V6 certificate.

### Statement B (Conditional Global Vertex-Cover Lower Bound $\tau(G_{\mathrm{sh}}(S)) \ge 3$)

**Theorem B (`CLAIMED`, conditional on named hypothesis `V4V6HeadClosures S`).**
Let $S : \mathrm{Finset}\ \mathrm{Row}$ satisfy `CoversAllInt S`, `DistinctOddModuliGtOne S`, **and** Flight 8's bundled hypothesis `V4V6HeadClosures S` (Flight 8 `Target.lean` L684–692, covering the 15 explicit pairs in `v4v6ExplicitPairs` and 7 variable-size `RecipTailClosed` families). Then for every finite set $A : \mathrm{Finset}\ \mathbb{N}$ satisfying `IsVertexCoverOfGsh S A` (L303–304),
$$3 \le |A| \qquad \text{(i.e., } \tau(G_{\mathrm{sh}}(S)) \ge 3 \text{)}.$$

*Proof of Statement B from Statement A + Flight 8 Clause 5:* Immediate from Statement A(1) (`HeadDistortionClosed (headTuple35 {11, 13}) S`) plugged directly into the 4th conjunct of Flight 8's `EndToEndUnique1113ClosureProp` (L1004–1022, `LEAN`). $\square$

> **Adjudication separation:** Because `V4V6HeadClosures S` is kept as an explicit hypothesis of Theorem B (and its 22 constituent heads are currently externally backed only by `MEASURED` V4/V6 runs), a referee `PASS` on this Link 2 proof validates **Statement A** unconditionally (modulo the sealed `LEAN` Flights 8–9 and `CHECKED` `cert_v7_tau3/`), while leaving unconditional $\tau(G_{\mathrm{sh}}(S)) \ge 3$ pending mutual-blind `CHECKED` closure (plus Link 1/Link 2 coverage) of `V4V6HeadClosures S`.

---

### 1.1 Brutally Honest Cross-Boundary Seam & Glue Audit

Every seam between Flight 8 (`LEAN`), Flight 9 (`LEAN`), and `CLAIM_V7_BLIND.txt` (`CHECKED`) has been audited line by line. Zero arithmetic or directed-rounding gaps were found; all syntactic, structural, and scope boundaries are recorded explicitly below:

| # | Seam / Interface Boundary | Classification | Exact Finding & Resolution |
|---|---|---|---|
| **S1** | `V4V6HeadClosures S` vs. `cert_v7_tau3` | `[SCOPE BOUNDARY]` | `cert_v7_tau3` and Flight 9 (`ValidTailPair p₁ p₂`, $p_1 \ge 11, p_2 \ge 13$) serve Statement A (`H = {3, 5, 11, 13}`). The 22 heads in `V4V6HeadClosures S` remain an explicit hypothesis in Statement B. |
| **S2** | Flight 8 vs. Flight 9 module isolation | `[GLUE GAP: Lean cross-module import]` | Flights 8 & 9 are sealed in separate Lean files with zero cross-flight imports. Both sides are now verbatim-exposed in `FLIGHTS_8_9_EXACT_SIGNATURES.md`: `Row` (F8 L267, F9 L73), `InClass` (F8 L270, F9 L75–76), `DistinctOddModuliGtOne` (F8 L280–282, F9 L82–84), `FinProb` / `.prob` / `.exp` / `finProbPi` / `hinge` / `indQ` (F8 L92–119, F9 L87–109), `PrimeSurv` (F8 L344–345, F9 L112–113), and `primeSurvProb` (F8 L348–356, F9 L116–123) are character-for-character identical. For `headTuple35 {11, 13}` vs. `headTuple4 11 13 = ![3, 5, 11, 13]` (`Fin 4` cast), F8 `crtFibreMeasure.pmf` (L366) is `∏ i, 1 / (PrimeSurv (P i) (H i) S).card`, and F9 `crtFibreMeasure4` (L153–156) = `finProbPi (fun i => primeSurvProb ...)` expands via F9 L101 & L118 to the identical product pmf; `ActiveOnHead`/`hitHeadMixed`/`liveHeadFibre`/`pureStageCount` match their `4`-suffixed F9 copies identically (F8 L380–403, L586–588 vs. F9 L159–183). Connecting them *inside Lean* requires only a thin import glue module (zero mathematical gap). |
| **S3** | Stage decomposition & `CoupledMasterRHS` = `coupledMasterSum4` | **CLOSED (Lemma 2.1)** | Canonical choice $H_0 \ge 2$, $H_i \ge 1$, $q_0, \dots, q_{m-1} =$ all primes in $[7, \max(7, P_{\max}(S))] \setminus \{3, 5, 11, 13\}$ (so $q_0 = 7$, zero skipped primes), $\delta_j = 1 - 1/\gamma_{q_j}$, and exact finite `UnitGrid`s yields term-for-term equality `CoupledMasterRHS = coupledMasterSum4`. |
| **S4** | Finite `(A, B)` in Flight 9 Clause 4d vs. infinite-depth `exc[k]` in `CLAIM_V7_BLIND.txt` | **CLOSED (Lemma 2.2)** | Proved monotonic in `(A, B)` with exact mass conservation $M_{\mathrm{br},v}$ at every finite `(A, B)` (giving exact negative-$t$ cancellation), exact affine interpolation on $[k, k+1]$ for $0 \le t \le 400$, and AM-GM cubic Markov $(x - t)_+ \le \frac{4}{27 t^2} x^3$ for $t > 400$. |
| **S5** | Vertex indexing: Flight 9 `sVert4`/`sVert3` vs. `CLAIM_V7_BLIND.txt` `verts_s_4`/`verts_s_3` | **CLOSED (Lemma 2.2(e))** | Flight 9 halves cells `(1, 3)` (`(0, 3)` for SubA), while `CLAIM_V7_BLIND.txt` halves cells `(2, 4)`. Identical term-for-term via branch-preserving permutations `(1 2)`, `(3 4)`, and `(0 2)` (at $w_0 = 0$). Verified 299/299 multiset match in exact $\mathbb{Q}$. |
| **S6** | `secantStage7`, `cell45LHSubA/B`, `case0HeadBound`, `case1HeadBound` | **CLOSED (Lemma 2.2(f))** | Bit-for-bit identical rational formulas on all 299 endpoints (strict threshold order $c_3/27 < q_{\max} < q_{R\mathrm{cut}} < q_R$, $q_{\max} < q_B$, $c_p/p < t_{\mathrm{len}}$ verified on all 297 Case-2 endpoints). |
| **S7** | `L_v < 1` assertion hygiene in `CLAIM_V7_BLIND.txt` | `[HYGIENE NOTE — 0 SOUNDNESS GAP]` | `CLAIM_V7_BLIND.txt` L95 asserts `cov[i][j] < 1` and L139 asserts `M_br0 >= 1 - L_v`, but does not include a standalone `assert L_v < 1` line before multiplying by `(Ld_v - Ln_v)` at L269–270. Independently verified over all 299 endpoints in exact $\mathbb{Q}$: $\max_{v} L_v = \frac{1645}{2673} \approx 0.615413 < 1$ ($\min_v (1 - L_v) = \frac{1028}{2673} \approx 0.384587 > 0$). |
| **S8** | DP clamping, `ac` cutoff, `ceil_div` rounding, & RS1962 tail | **CLOSED (Sections 3–5)** | **Zero non-conservative rounding or clamping gaps found.** Every single formula in `CLAIM_V7_BLIND.txt` L37–298 is proved conservative in Sections 3–5. |

---

## 2. Exact Instantiation of Flights 8 & 9 and Reduction to Infinite-Depth Endpoint Bounds

Fix an arbitrary finite set $S : \mathrm{Finset}\ \mathrm{Row}$ satisfying `CoversAllInt S ∧ DistinctOddModuliGtOne S`, and fix the 4-prime head $P := (3, 5, 11, 13)$ (`headTuple4 11 13`, extensionally identical to `headTuple35 {11, 13}` on `Fin 4`). Let $P_{\mathrm{tail}} := (11, 13)$, $s_{\mathrm{bud}} := (\frac{1}{3}, \frac{1}{9}, \frac{1}{11})$, and $c_p := \frac{p-1}{p-2}$ for $p \in \{5, 11, 13\}$.

Let $B_{\mathrm{head}} := 60{,}000$, $N_{\mathrm{cut}} := 2^{24} = 16{,}777{,}216$, $S_{\mathrm{scale}} := 10^{30}$, $\theta := \frac{1}{20}$, $\mathrm{max\_k} := 400$, and $(A_M, B_{5,M}, B_{11,M}, B_{13,M}) := (16, 10, 6, 6)$. Let
$$\mathcal{P}_{\mathrm{ext}} := \{p \text{ prime} : p \ge 7,\ p \notin \{11, 13\}\} = \{7, 17, 19, 23, \dots\}$$
enumerated in strictly increasing order as $p_0 < p_1 < p_2 < \cdots$ (so $p_0 = 7$, $p_1 = 17$, $p_{6051} = 59{,}999$, $p_{6052} = 60{,}013$, $p_{1077865} = 16{,}777{,}213$, $p_{1077866} = 16{,}777{,}259$).

For every $p \in \mathcal{P}_{\mathrm{ext}}$, define the rational distortion parameter $\gamma_p \in \mathbb{Q}$ from `schedules_v7.json` (`V7_TAU3_35_11_13`):
$$\gamma_p := \begin{cases} \texttt{sched}[p] \in (1, p) & \text{if } p \le B_{\mathrm{head}} \quad (\text{in particular } \gamma_7 = 2), \\ 2 & \text{if } p > B_{\mathrm{head}}, \end{cases}$$
and set
$$\delta_p := 1 - \frac{1}{\gamma_p} \in \left(0, 1 - \frac{1}{p}\right), \qquad K_p := (p - 1)\delta_p = (p - 1)\left(1 - \frac{1}{\gamma_p}\right) > 0, \qquad \mathrm{fac}_p := \frac{\gamma_p}{p - 1} > 0.$$
(For $p = 7$: $\gamma_7 = 2$, $\delta_7 = \frac{1}{2}$, $K_7 = 3$, $\mathrm{fac}_7 = \frac{1}{3}$. Across all $6{,}052$ primes $p \in P_{\mathrm{head}}$, strict parsing verifies $0 < g_d < g_n < p g_d$, $\gamma_p \in [1.275, 2.475]$, and $K_p \in [3, 14{,}544.97]$.)

### Lemma 2.1 (Canonical Stage Decomposition and Term-for-Term Equality `CoupledMasterRHS = coupledMasterSum4`)

Define from the finite covering $S$:
1. Head exponents $H : \mathrm{Fin}\ 4 \to \mathbb{N}$ by
   $$H(0) := \max\bigl(2,\ \max_{c \in S} v_3(c.2)\bigr), \qquad H(i) := \max\bigl(1,\ \max_{c \in S} v_{P(i)}(c.2)\bigr) \quad (i \in \{1, 2, 3\}).$$
2. Exterior prime horizon $P_{\max}(S) := \max\bigl(\{7\} \cup \{p \text{ prime} : \exists c \in S,\ p \mid c.2\}\bigr)$, and let $m \ge 1$ be the exact index count such that $\{q_0, \dots, q_{m-1}\} = \{p \in \mathcal{P}_{\mathrm{ext}} : p \le P_{\max}(S)\}$ in strictly increasing order (`qAt j = p_j` for $0 \le j < m$, and `qAt k = p_k` for all $k \in \mathbb{N}$).
3. Exterior exponents $e_j := \max\bigl(1,\ \max_{c \in S} v_{q_j}(c.2)\bigr)$ for $0 \le j < m$ (and extend `eAt k := 1` for $k \ge m$), and distortion schedule $\delta(k) := \delta_{p_k} \in (0, 1)$ for all $k \in \mathbb{N}$.
4. For every $j \in \mathrm{Fin}\ m$ and $i \in \mathrm{Fin}\ j$, since $1 < \gamma_{q_i} < q_i$, Flight 8's `stageCap` (F8 L604–605) satisfies $\mathrm{stageCap}(q, \delta, i, 0) = 1$ and, for every $a \ge 1$,
   $$\mathrm{stageCap}(q, \delta, i, a) = \min\!\left(1, \frac{\gamma_{q_i}}{q_i^a}\right) = \frac{\gamma_{q_i}}{q_i^a} \in (0, 1).$$
   Define the Flight 8 `UnitGrid` (F8 L139–144) $G_{j, i}$ with $G_{j, i}.m := e_i + 1$ and strictly increasing breakpoints $b : \mathrm{Fin}\,(e_i + 2) \to \mathbb{Q}$ given by
   $$b(0) = 0 \;<\; b(1) = \frac{\gamma_{q_i}}{q_i^{e_i}} \;<\; b(2) = \frac{\gamma_{q_i}}{q_i^{e_i - 1}} \;<\; \cdots \;<\; b(e_i) = \frac{\gamma_{q_i}}{q_i} \;<\; b(e_i + 1) = 1.$$

Then:
- `(P, H, qAt, eAt, m)` satisfies Flight 8's `ValidStageDecomp` (F8 L475–481, with `StageMod` L416 and `extMod qAt eAt m = ∏ j : Fin m, (qAt j)^(eAt j)` L471–472) AND Flight 9's `ValidHeadExponents4 (headTuple4 11 13) H S` (F9 L144–146), with `qAt 0 = 7`, $\forall k,\ 0 \le \delta(k) < 1$, and `(G j i).covers (stageCap qAt δ i a)` (F8 L147–148) for **all** $a \in \{0, \dots, e_i\}$ (at $a = 0$: $b(e_i + 1) = 1 = \mathrm{stageCap}(q, \delta, i, 0)$; at $1 \le a \le e_i$: $b(e_i + 1 - a) = \gamma_{q_i}/q_i^a = \mathrm{stageCap}(q, \delta, i, a)$).
- By Flight 8 `UnitGrid.len` (F8 L151–152, `G.b k.succ - G.b k.castSucc`) and `gridProdWeight` (F8 L155–156, `∏ i : Fin j, (G j i).len (u i)`), the random variable $Y_j^{(\mathrm{fin})}(u) := \mathrm{alignedExtProd}(q, e, \delta, j, G_j, u)$ (F8 L608–614) under `gridProdWeight (G j)` has the exact law of the independent finite-depth product
  $$Y_j^{(\mathrm{fin})} = \prod_{i = 0}^{j - 1} \bigl(1 + T_{q_i}^{(e_i)}\bigr), \qquad \mathbb{P}\bigl(1 + T_{q_i}^{(e_i)} \ge 1 + a\bigr) = \begin{cases} \gamma_{q_i}/q_i^a & (1 \le a \le e_i), \\ 0 & (a > e_i). \end{cases}$$
- Defining the finite index type
  $$\iota := \sum_{\substack{j \in \mathrm{Fin}\ m \\ j \ge 1}} \Bigl(\{e \in \mathbb{N} : 1 \le e \le e_j\} \times \prod_{i \in \mathrm{Fin}\ j} \mathrm{Fin}\,(G_{j,i}.m)\Bigr)$$
  with $q_k(j, e, u) := q_j$, $e_k(j, e, u) := e$, $c(j, e, u) := \frac{\gamma_{q_j}}{q_j^e} \cdot \mathrm{gridProdWeight}(G_j, u) > 0$, and $t(j, e, u) := (K_{q_j} + 1) - Y_j^{(\mathrm{fin})}(u)$, we have **exact term-for-term equality** (identifying Flight 8 `crtFibreMeasure`/`hitHeadMixed`/`liveHeadFibre`/`pureStageCount` with their character-for-character matching Flight 9 copies via `Fin 4`, Seam S2):
  $$\mathrm{CoupledMasterRHS}(P, H, q, e, m, S, \mathrm{hne}, \delta, G) \;=\; \mathrm{coupledMasterSum4}(11, 13, H, S, \mathrm{hne}, q_k, e_k, e_0, \gamma_7, K_7, c, t),$$
  and Flight 9's base parameter `J_base` equals
  $$J_{\mathrm{base}}(S) \;:=\; \sum_{k \in \iota} c_k \,(-t_k)_+ \;=\; \sum_{j = 1}^{m - 1} \left(\sum_{e = 1}^{e_j} \frac{\gamma_{q_j}}{q_j^e}\right) \mathbb{E}\!\left[\bigl(Y_j^{(\mathrm{fin})} - (K_{q_j} + 1)\bigr)_+\right].$$

*Proof.*
1. **Divisibility (`ValidStageDecomp`):** By `headMod` (F8 L322–323), `StageMod` (F8 L416), and `extMod` (F8 L471–472), $\mathrm{headMod}(P, H) \cdot \mathrm{extMod}(q, e, m) = \bigl(\prod_{i=0}^{3} P(i)^{H(i)}\bigr)\bigl(\prod_{j=0}^{m-1} q_j^{e_j}\bigr)$. Every $c \in S$ has odd modulus $c.2 > 1$, so every prime factor of $c.2$ lies in $\{3, 5, 11, 13\} \cup \{q_0, \dots, q_{m-1}\}$ with valuation $\le H(i)$ or $\le e_j$, hence $c.2 \mid \mathrm{headMod}(P, H) \cdot \mathrm{extMod}(q, e, m)$.
2. **Exact grid law (`UnitGrid.len`, `gridProdWeight`, `alignedFactor`):** For each $i \in \mathrm{Fin}\ j$ and cell index $k \in \mathrm{Fin}\,(e_i + 1)$, `UnitGrid.len` (F8 L151–152) assigns cell weight $b(k+1) - b(k)$ and `alignedFactor` (F8 L608–609, with `indQ` F8 L119) assigns cell value $\sum_{a=0}^{e_i} \mathbf{1}_{b(k+1) \le r_i(a)}$:
   - $k = 0$: $b(1) = \gamma_{q_i}/q_i^{e_i} \le r_i(a)$ for all $a \in \{0, \dots, e_i\}$ $\implies$ value $1 + e_i$, weight $b(1) - b(0) = \gamma_{q_i}/q_i^{e_i}$;
   - $1 \le k \le e_i - 1$: $b(k+1) = \gamma_{q_i}/q_i^{e_i - k} \le r_i(a)$ iff $a \in \{0, \dots, e_i - k\}$ $\implies$ value $1 + e_i - k$, weight $\gamma_{q_i}/q_i^{e_i - k} - \gamma_{q_i}/q_i^{e_i - k + 1}$;
   - $k = e_i$: $b(e_i + 1) = 1 \le r_i(a)$ iff $a = 0$ (since $r_i(1) = \gamma_{q_i}/q_i < 1$) $\implies$ value $1$, weight $1 - \gamma_{q_i}/q_i$.
   Hence the pushforward of `UnitGrid.len` by `alignedFactor` is the exact law of $1 + T_{q_i}^{(e_i)}$, and by `gridProdWeight` (F8 L155–156, product of interval lengths) and `alignedExtProd` (F8 L612–614, product of `alignedFactor`s), the joint law over $u \in \prod_{i \in \mathrm{Fin}\ j} \mathrm{Fin}\,(G_{j,i}.m)$ is the independent product law $Y_j^{(\mathrm{fin})}$.
3. **Stage $j = 0$, remaining stages $j \ge 1$, and cross-flight measure transport:** At $j = 0$ ($q_0 = 7$), $\mathrm{Fin}\ 0$ is empty, so both `gridProdWeight` (F8 L156, $\prod_{i : \mathrm{Fin}\ 0} \cdots = 1$) and `alignedExtProd` (F8 L614, $\prod_{i : \mathrm{Fin}\ 0} \cdots = 1$) equal $1$ on the unique tuple $u$; hence $\mathrm{hinge}(N_{7^e} + 1 - (K_7 + 1)) = \mathrm{hinge}(N_{7^e} - K_7)$ (F8 L116, F9 L107) and $\gamma_7 / 7^e = (\gamma_7 / 6)(6 / 7^e)$. (When $m = 1$, $\iota$ is empty and $J_{\mathrm{base}}(S) = 0$; Flight 9 Clause 4d L934–946 requires no nonemptiness of $\iota$.) By the verbatim cross-flight identities of Seam S2 — specifically `PrimeSurv` (F8 L344–345 = F9 L112–113), `primeSurvProb` (F8 L348–356 = F9 L116–123), and `crtFibreMeasure.pmf` (F8 L366) = `finProbPi (fun i => primeSurvProb ...).pmf` (F9 L101, L118, L156) = $\prod_{i : \mathrm{Fin}\ 4} 1 / |\mathrm{PrimeSurv}(P(i), H(i), S)|$, together with identical `hitHeadMixed`/`liveHeadFibre`/`pureStageCount` — summing $j = 0$ and $j \in \{1, \dots, m - 1\}$ yields `CoupledMasterRHS = coupledMasterSum4` and the formula for $J_{\mathrm{base}}(S)$ identically. $\square$

---

### Lemma 2.2 (Finite-Depth `(A, B)` to Infinite-Depth Dominance, Negative-$t$ Cancellation, and Endpoint Identities)

Fix $A := \max(3, H(0))$ and $B := \max(1, H(1), H(2), H(3))$, so Flight 9 Clause 4d's hypotheses (`Target.lean` L939) hold for the covering $S$. Index the $n_v = 299$ endpoints of Flight 9's `All299EndpointsLe` (L853–874) as $v \in \{0, \dots, 298\}$:
- $216$ Subcase-B endpoints (`sVert4` $\times \{0,1,2\}^3 \times \{0, \frac{4}{15}\}$),
- $81$ Subcase-A endpoints (`sVert3` $\times \{0,1,2\}^3$, $w_0 = 0$),
- $1$ Case-1 unshrunk endpoint ($c_3 = \frac{18}{11}$, $L_{c_1} = \frac{637}{1089}$), and
- $1$ Case-0 unshrunk endpoint ($c_3 = \frac{6}{5}$, $L_{c_0} = \frac{223}{495}$).

For each endpoint $v$, let $L_v$, $M_{\mathrm{br},v}$, $E_v^{(A,B)}(t)$, and $\mathrm{Sec}_{7,v}(K_7)$ denote Flight 9's finite-depth endpoint quantities (`cell45LHSubB`/`SubA`/`case1HeadBound`/`case0HeadBound`, `cell45TotalMass` or $1$, `cell45Exp` or `unshrunkHeadExp`, and `secantStage7` or `unshrunkHeadExp` at $K_7$). Let $\mu_v^{(\infty)}$ be the corresponding infinite-depth discrete nonnegative measure on $\mathbb{Z}_{\ge 1}$ defined in `CLAIM_V7_BLIND.txt` Helpers 2A & 2C, with total mass $M_{\mathrm{br},v}$, first moment $E_{1,v}^{(\infty)}$, third moment $E_{3,v}^{(\infty)}$, and excess function
$$E_v^{(\infty)}(t) \;:=\; \sum_{m = 1}^{\infty} \mu_v^{(\infty)}(\{m\}) \,(m - t)_+ \qquad (t \in \mathbb{R}).$$

Then for every endpoint $v \in \{0, \dots, 298\}$ and every finite $A \ge 3$, $B \ge 1$:

**(a) Exact finite-depth total mass conservation and negative-$t$ identity.**
The total mass of $E_v^{(A,B)}$ equals $M_{\mathrm{br},v}$ **independently of $(A, B)$**. Consequently, for every $t \le 0$,
$$E_v^{(A,B)}(t) \;=\; E_v^{(A,B)}(0) + M_{\mathrm{br},v} (-t), \qquad E_v^{(\infty)}(t) \;=\; E_v^{(\infty)}(0) + M_{\mathrm{br},v} (-t).$$

**(b) Exact finite-to-infinite monotonicity.**
For every $t \in \mathbb{Q}$,
$$0 \;\le\; E_v^{(A,B)}(t) \;\le\; E_v^{(\infty)}(t).$$

**(c) Exact integer representation, affine interpolation on $[0, 400]$, and cubic Markov bound on $(400, \infty)$.**
- For every integer $k \in \{0, 1, \dots, 401\}$,
  $$E_v^{(\infty)}(k) \;=\; E_{1,v}^{(\infty)} - k M_{\mathrm{br},v} + \sum_{1 \le m < k} (k - m)\,\mu_v^{(\infty)}(\{m\}),$$
  which — given the independently computed exact closed-form $E_{1,v}^{(\infty)}$ and $M_{\mathrm{br},v}$ — depends ONLY on the individual point masses $\mu_v^{(\infty)}(\{m\})$ for $m \le 400$ (`CLAIM_V7_BLIND.txt` L67, L160 compute this with **zero dropped mass**; since every convolution factor is $\ge 1$, discarding products $> 400$ never drops any contributing atom $m < k \le 401$).
- For every $t = k + r \in [0, 400]$ with $k = \lfloor t \rfloor \in \{0, \dots, 400\}$ and $r \in [0, 1)$ (note $k + 1 \le 400$ whenever $r > 0$), because $\mu_v^{(\infty)}$ is supported on $\mathbb{Z}_{\ge 1}$, $u \mapsto (m - u)_+$ is affine on $[k, k+1]$ for every $m \in \mathbb{Z}_{\ge 1}$, so
  $$E_v^{(\infty)}(t) \;=\; (1 - r)\,E_v^{(\infty)}(k) + r\,E_v^{(\infty)}(k + 1).$$
- For every $t > 0$, by the elementary AM-GM inequality on $\bigl(x - t,\ \frac{t}{2},\ \frac{t}{2}\bigr)$ for $x > t$,
  $$(x - t)\cdot \frac{t^2}{4} \;\le\; \left(\frac{(x - t) + \frac{t}{2} + \frac{t}{2}}{3}\right)^3 = \frac{x^3}{27} \implies (x - t)_+ \;\le\; \frac{4}{27 t^2}\,x^3 \quad (\forall x \ge 0).$$
  Integrating against $\mu_v^{(\infty)}$ yields
  $$E_v^{(\infty)}(t) \;\le\; \frac{4}{27 t^2}\,E_{3,v}^{(\infty)} \;\le\; \frac{4}{27 t^2}\,e_{3,0}, \qquad e_{3,0} := \frac{1{,}308{,}194{,}947}{5{,}702{,}400}.$$

**(d) Exact closed-form moments and verified endpoint inequalities.**
For all $299$ endpoints:
- $L_v \in \bigl[\frac{1283}{4950},\ \frac{1645}{2673}\bigr] \subset (0, 1)$, so $1 - L_v = \frac{L_{d,v} - L_{n,v}}{L_{d,v}} \ge \frac{1028}{2673} > 0$, and in reduced fraction form $L_v = L_{n,v}/L_{d,v}$, $\min_v (L_{d,v} - L_{n,v}) = 5 > 0$ (attained at `SubA` with $L_v = \frac{6}{11}$; Case 0 gives $495 - 223 = 272$ and Case 1 gives $1089 - 637 = 452$).
- $M_{\mathrm{br},v} \in \bigl[\frac{1723}{2673},\ 1\bigr] \subseteq (0, 1]$, and $M_{\mathrm{br},v} - (1 - L_v) \ge \frac{241}{990} > 0$ (for Cases 0 & 1, $M_{\mathrm{br},v} = 1$ and $1 - (1 - L_c) = L_c \ge \frac{223}{495} > 0$). Thus $1 - L_v - M_{\mathrm{br},v} \le 0$ for all $299$ endpoints.
- $E_{3,v}^{(\infty)} \le e_{3,0} = \frac{1{,}308{,}194{,}947}{5{,}702{,}400}$ (attained with exact equality on Case-2 vertex $v_B$, $v_R = v_B = 0$, $w_0 = 0$, where $\mathrm{pair}_3(\frac{2}{3}, \frac{1}{3}) = \frac{31}{2} = 1 + 2\cdot\frac{58}{8}$; Case 0 has $E_3 = \frac{4{,}093{,}384{,}189}{28{,}512{,}000}$ and Case 1 has $E_3 = \frac{11{,}942{,}553{,}871}{62{,}726{,}400}$).

**(e) Permutation equivalence of Flight 9 and `CLAIM_V7_BLIND.txt` vertex sets (Seam S5).**
Flight 9's `sVert4` (`sVert6 0, 1, 2, 4`) and `sVert3` (`sVert6 0, 1, 4`) map bijectively onto `CLAIM_V7_BLIND.txt`'s `verts_s_4` (`sVert6 5, 3, 1, 0`) and `verts_s_3` (`sVert6 5, 3, 0`) via the branch-preserving permutations $(1\ 2)$ (swapping cells $1, 2$ inside Branch $R \setminus \{0\}$), $(3\ 4)$ (swapping cells $3, 4$ inside Branch $B$), and $(0\ 2)$ (inside Branch $R$ when $w_0 = 0$). All four functionals `cell45LHSubA/B`, `cell45Exp`, `cell45TotalMass`, and `secantStage7` are invariant under these permutations (proved in Flight 9 Clause 3 L822–828 for `secantStage7` and immediate by symmetry of `qR`, `qRcut`, `qB`, `qmax`, `M3` and the config suprema for the others).

**(f) Exact equality of `secantStage7` and `secant_stage7_Q`, and of `cell45LHSubA/B` and `max_L_subcase_exact` (Seam S6).**
On all 297 Case-2 endpoints, `Mod9CellWeights s` and `v5R, v5B <= 1/3`, `w0 <= 4/15`, `vR12, vB12 <= s_bud` imply strict threshold ordering $0 < c_3/27 < q_{\max} < q_{R\mathrm{cut}} < q_R$, $q_{\max} < q_B$, $4/15 < 1 - v_{5R} - w_0$, $4/15 < 1 - v_{5B}$, $10/99 < 8/9 \le 1 - v_{11}$, and $12/143 < 10/11 \le 1 - v_{13}$. Hence `CLAIM_V7_BLIND.txt`'s `gridQ` produces the identical weight-level partition as Flight 9's `mod3LevelWt` and `primeLevelWt`, `TAIL_UNIF_Q` equals `secantTailUnif (tailPair 11 13) 16 10 6 6` $= \frac{35{,}807{,}678{,}729{,}503{,}757{,}954{,}752}{71{,}174{,}026{,}210{,}764{,}224{,}626{,}505{,}859{,}375} \approx 5.031 \times 10^{-7} < 6 \times 10^{-7}$, and `bslQ` equals `secantBaseBox + secantWBox` term-for-term. Likewise `max_L_subcase_exact` (`y5_mode = "B"`, `"R0"`) equals `cell45LHSubA` / `cell45LHSubB` term-for-term, and `L_c0 = 223/495`, `L_c1 = 637/1089` match Flight 9 Clause 4e (L950–951).

*Proof of (a)–(d).*
1. **Case 0 and Case 1 (`unshrunkHeadExp`):** For each prime $p \in \{3, 5, 11, 13\}$, `primeUnshrunkAtom p cp B b` sums over $b = 0, \dots, B$ to $(1 - c_p/p) + \sum_{b=1}^{B-1} c_p(p^{-b} - p^{-b-1}) + c_p/p^B = 1$ (independent of $B$). Thus the 4-fold product measure has total mass $1$, and for $t \le 0$ every atom $m \ge 1$ satisfies $(m - t)_+ = m + (-t)$, giving (a). Increasing $A \to A+1$ (or $B \to B+1$) replaces the top atom $c_p/p^B$ at $B+1$ by $(c_p/p^B - c_p/p^{B+1})$ at $B+1$ and $c_p/p^{B+1}$ at $B+2$; since $m \mapsto (m - t)_+$ is nondecreasing and every other factor is $\ge 1$, the expectation is monotonically nondecreasing in $(A, B)$ and converges monotonically to $E_v^{(\infty)}(t)$ (bounded uniformly by the finite quantity $\prod_p (1 + c_p/(p-1)) + (-t)_+$ for all $t \in \mathbb{Q}$, since $(m - t)_+ \le m + (-t)_+$), proving (b).
2. **Case 2 (`cell45Exp`):** For every finite $A \ge 3$ and $B \ge 1$:
   - In `cellPhiFin s s_br A m t`, the coefficients sum to $(q_{\mathrm{br}} - q_{\max}) + (q_{\max} - c_3/27) + \sum_{a=3}^{A-1}(c_3/3^a - c_3/3^{a+1}) + c_3/3^A = q_{\mathrm{br}}$ (independent of $A$), and all coefficients are strictly positive since $q_{\mathrm{br}} > q_{\max} > c_3/27$.
   - In `cellPairFin`, total mass is $\max(q_a, q_b) + \min(q_a, q_b) = q_a + q_b$.
   - In `cell45Term` (`Target.lean` L394–410), rewrite the Zone-A term `cell45Zone5 - (4/15)*cA1` by combining `len_A * cA1 - (4/15) * cA1 = (len_A - 4/15) * cA1`. Because $v_{5R} \le \frac{1}{3}$, $w_0 \le \frac{4}{15}$, and $v_{5B} \le \frac{1}{3}$, we have $t_{R\mathrm{cut}} = 1 - v_{5R} - w_0 \ge \frac{2}{5} > \frac{4}{15}$ and $t_{B\mathrm{top}} = 1 - v_{5B} \ge \frac{2}{3} > \frac{4}{15}$, so $\mathrm{len}_A - \frac{4}{15} \ge \frac{2}{15} > 0$, while $\mathrm{len}_B, \dots, \mathrm{len}_E \ge 0$ and `prime5HighAtom B b5` $\ge 0$ sums to $\frac{4}{15}$ (independent of $B$).
   - For $p \in \{11, 13\}$, `primeBranchAtom p B v b` is strictly positive for all $b \in \{0, \dots, B\}$ (at $b = 0$: $1 - c_p/p - v \ge 1 - \frac{2p-1}{p(p-2)} \ge \frac{78}{99} > 0$) and sums to $1 - v$ (independent of $B$). Moreover, `wRB >= 0`, `wRo = wR - wRB >= 0`, and `wBo = wB - wRB >= 0` for every $(b_1, b_2)$ because $v$ enters ONLY at $b = 0$ and $\max(v_R, v_B) \ge v_R, v_B$.
   - Summing total mass across all 5 zones gives $((\mathrm{len}_A + \mathrm{len}_C) q_R + (\mathrm{len}_B + \mathrm{len}_D) q_{R\mathrm{cut}})(1 - v_{R1})(1 - v_{R2}) + (\mathrm{len}_A + \mathrm{len}_B + \mathrm{len}_E) q_B (1 - v_{B1})(1 - v_{B2}) = (q_R t_{R\mathrm{top}} - q_0 w_0)(1 - v_{R1})(1 - v_{R2}) + q_B t_{B\mathrm{top}}(1 - v_{B1})(1 - v_{B2}) = \mathrm{cell45TotalMass} = M_{\mathrm{br},v}$ identically for every finite $A \ge 3, B \ge 1$, proving (a).
   - Monotonicity in $A$: increasing $A \to A+1$ splits $c_3/3^A$ at $(A+1)m$ into $(1 - \frac{1}{3})c_3/3^A$ at $(A+1)m$ and $\frac{1}{3}c_3/3^A$ at $(A+2)m$, increasing every `cellPhiFin` and `cellPairFin`, and every outer zone/branch coefficient is $\ge 0$.
   - Monotonicity in $B$: in $b_5$, increasing $B \to B+1$ splits `prime5HighAtom B B` $= \frac{4/3}{5^B}$ at $m_{12}(B+1)$ upward to $m_{12}(B+2)$. In $b_1$ (and identically $b_2$), for any $(b_1, b_2)$ with $b_1 = B \ge 1$, `primeBranchAtom p_1 B v B` $= c_{p_1}/p_1^B$ is **independent of $v$**, so $w_{RB}, w_{Ro}, w_{Bo}$ ALL share the common factor $c_{p_1}/p_1^B$; splitting $B \to B+1$ shifts mass $\frac{1}{p_1}$ of that factor from $m_{12}$ to $\frac{B+2}{B+1} m_{12} > m_{12}$, increasing every nonnegative zone and $b_5$ term. Taking $A, B \to \infty$ gives $E_v^{(A,B)}(t) \le E_v^{(\infty)}(t)$, proving (b).
3. **Closed-form moments in Helper 2C (`CLAIM_V7_BLIND.txt` L120–137):** By Abel summation on the infinite geometric tails:
   - For $p \in \{5, 11, 13\}$: $\sum_{b \ge 1} ((1+b) - b)\frac{c_p}{p^b} = \frac{c_p}{p-1} = s_p$, and $\sum_{b \ge 1} ((1+b)^3 - b^3)\frac{c_p}{p^b} = c_p \sum_{b \ge 1}\frac{3b^2 + 3b + 1}{p^b} = c_p \frac{7p^2 - 2p + 1}{(p-1)^3} = \texttt{e3\_jump}(p)$ (in particular $\texttt{e3\_jump}(5) = \frac{4}{3}\cdot\frac{166}{64} = \frac{83}{24}$).
   - For $p = 3$ on `phi1`/`phi3`:
     $$\sum_{a \ge 3} \left(\frac{a+1}{3^a} - \frac{a+1}{3^{a+1}}\right) = \frac{4}{27} + \sum_{a \ge 4}\frac{1}{3^a} = \frac{4}{27} + \frac{1}{54} = \frac{1}{6} \implies 2(q_b - q_{\max}) + 3(q_{\max} - \tfrac{c_3}{27}) + \tfrac{c_3}{6} = 2q_b + q_{\max} + \frac{c_3}{18},$$
     $$\sum_{a \ge 3} (a + 1)^3\!\left(\frac{1}{3^a} - \frac{1}{3^{a+1}}\right) = \frac{4^3}{27} + \sum_{a \ge 4}\frac{3a^2 + 3a + 1}{3^a} = 1 + \sum_{a \ge 3}\frac{3a^2 + 3a + 1}{3^a} = 1 + \left(\frac{58}{8} - \frac{7}{3} - \frac{19}{9}\right) = 1 + \frac{101}{36},$$
     hence $8(q_b - q_{\max}) + 27(q_{\max} - \frac{c_3}{27}) + c_3\!\left(1 + \frac{101}{36}\right) = 8q_b + 19q_{\max} + \frac{101}{36} c_3$.
   Hence `E1_br0` and `E3_br0` in `CLAIM_V7_BLIND.txt` L126–137 are exact rational identities for $\mu_v^{(\infty)}$. Part (c) follows from the integer-support identity $(m - k)_+ = (m - k) + (k - m)\mathbf{1}_{m < k}$ summed over $m \ge 1$, plus AM-GM. Part (d) is verified directly on all 299 endpoints in [verify_link2_invariants_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/verify_link2_invariants_exact.py). $\square$

---

### Lemma 2.3 (`e`-Sum Collapse, Nonnegative Net Functional $\phi_v^{(\infty)}$, and Infinite-Depth $Y_j$ Domination)

For each endpoint $v \in \{0, \dots, 298\}$ and every prime stage $p \in \mathcal{P}_{\mathrm{ext}} \setminus \{7\}$ ($p \ge 17$), define the **exact per-endpoint stage-$p$ functional** on $y \in [1, \infty)$:
$$\phi_{v, p}^{(\infty)}(y) \;:=\; E_v^{(\infty)}(K_p + 1 - y) + (1 - L_v - M_{\mathrm{br},v})\,\bigl(y - (K_p + 1)\bigr)_+.$$

Then:
1. **Explicit piecewise formula (exact cancellation of $M_{\mathrm{br},v}$ on $y > K_p + 1$):**
   $$\phi_{v, p}^{(\infty)}(y) \;=\; \begin{cases} E_v^{(\infty)}(K_p + 1 - y) & \text{if } 1 \le y \le K_p + 1, \\ E_v^{(\infty)}(0) + (1 - L_v)\,\bigl(y - (K_p + 1)\bigr) & \text{if } y > K_p + 1. \end{cases}$$
2. **Continuity, nonnegativity, and monotonicity (NO convexity needed!):**
   $\phi_{v, p}^{(\infty)} : [1, \infty) \to [0, \infty)$ is **continuous, nonnegative, and nondecreasing** on all of $[1, \infty)$.
   *(Remark on non-convexity: at $y = K_p + 1$, the left derivative is $M_{\mathrm{br},v}$ whereas the right derivative is $1 - L_v \le M_{\mathrm{br},v} - \frac{241}{990} < M_{\mathrm{br},v}$, so $\phi_{v, p}^{(\infty)}$ is **strictly concave across $y = K_p + 1$** and is NOT convex on $[1, \infty)$. Our proof in Section 3 uses ONLY monotonicity + first-order stochastic dominance, never convexity!)*
3. **Finite-depth $Y_j^{(\mathrm{fin})}$ vs. infinite-depth $Y_p^{(\infty)}$:**
   For every $p \in \mathcal{P}_{\mathrm{ext}}$, let $M_p \in \mathbb{Z}_{\ge 1}$ be an independent discrete random variable with tail law
   $$\mathbb{P}(M_p \ge 1 + a) = \frac{\gamma_p}{p^a} \qquad (\forall a \ge 1),$$
   and define the independent product $Y_p^{(\infty)} := \prod_{\substack{q \in \mathcal{P}_{\mathrm{ext}} \\ q < p}} M_q$ (with $Y_7^{(\infty)} \equiv 1$).
   Then for every $j \in \{1, \dots, m - 1\}$ with $p = q_j$:
   - On a common uniform probability space $(U_0, \dots, U_{j-1}) \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(0, 1)$, $1 + T_{q_i}^{(e_i)}(U_i) = 1 + \sum_{a=1}^{e_i} \mathbf{1}_{U_i \le \gamma_{q_i}/q_i^a} \le 1 + \sum_{a=1}^{\infty} \mathbf{1}_{U_i \le \gamma_{q_i}/q_i^a} = M_{q_i}(U_i)$ pathwise, so $Y_j^{(\mathrm{fin})} \le Y_{q_j}^{(\infty)}$ pathwise.
   - For every finite $A \ge 3, B \ge 1$, the finite-$S$ rescaled endpoint objective in Flight 9 (`All299EndpointsLe`, L853–874) satisfies:
     $$J_{\mathrm{base}}(S) \;\le\; \mathcal{J}_{\mathrm{base}} \;:=\; \sum_{\substack{p \in \mathcal{P}_{\mathrm{ext}} \\ p \ge 17}} \mathrm{fac}_p \,\mathbb{E}\!\left[\bigl(Y_p^{(\infty)} - (K_p + 1)\bigr)_+\right],$$
     $$F_v(S) \;\le\; \mathcal{F}_v \;:=\; L_v + \frac{\gamma_7}{6}\,\mathrm{Stage7}_v(K_7) + \sum_{\substack{p \in \mathcal{P}_{\mathrm{ext}} \\ p \ge 17}} \mathrm{fac}_p \,\mathbb{E}\!\left[\phi_{v, p}^{(\infty)}\!\left(Y_p^{(\infty)}\right)\right],$$
     where $\mathrm{Stage7}_v(K_7) = \mathrm{secantStage7}_v(K_7)$ for the 297 Case-2 endpoints and $E_v^{(\infty)}(K_7)$ for Cases 0 & 1.

*Proof.*
1. For $y > K_p + 1$, $t = K_p + 1 - y < 0$, so by Lemma 2.2(a), $E_v^{(\infty)}(t) = E_v^{(\infty)}(0) + M_{\mathrm{br},v}(y - K_p - 1)$. Adding $(1 - L_v - M_{\mathrm{br},v})(y - K_p - 1)$ cancels $M_{\mathrm{br},v}$ identically and leaves $E_v^{(\infty)}(0) + (1 - L_v)(y - K_p - 1)$.
2. On $[1, K_p + 1]$, $y \mapsto K_p + 1 - y$ is decreasing and $t \mapsto E_v^{(\infty)}(t)$ is continuous, nonnegative, and nonincreasing, so $y \mapsto E_v^{(\infty)}(K_p + 1 - y)$ is continuous, nonnegative, and nondecreasing. At $y = K_p + 1$, both branches equal $E_v^{(\infty)}(0)$. On $(K_p + 1, \infty)$, the function is affine with positive slope $1 - L_v \ge \frac{1028}{2673} > 0$.
3. By Lemma 2.1 and Flight 9's definition (`Target.lean` L648–673), the finite-$S$ rescaled endpoint value is
   $$F_v(S) = L_v + \frac{\gamma_7}{6}\,\mathrm{Stage7}_v^{(A,B)}(K_7) + \sum_{j = 1}^{m - 1} \left(\sum_{e = 1}^{e_j} \frac{\gamma_{q_j}}{q_j^e}\right) \mathbb{E}\!\left[E_v^{(A,B)}\!\bigl(K_{q_j} + 1 - Y_j^{(\mathrm{fin})}\bigr) + (1 - L_v - M_{\mathrm{br},v})\bigl(Y_j^{(\mathrm{fin})} - (K_{q_j} + 1)\bigr)_+\right].$$
   By Lemma 2.2(a)–(b), for EVERY $y \ge 1$ (treating $y \le K_{q_j} + 1$ and $y > K_{q_j} + 1$ separately using the exact cancellation at finite $(A, B)$!), the integrand at finite $(A, B)$ is bounded above by $\phi_{v, q_j}^{(\infty)}(y)$:
   - on $y \le K_{q_j} + 1$: $E_v^{(A,B)}(K_{q_j} + 1 - y) \le E_v^{(\infty)}(K_{q_j} + 1 - y) = \phi_{v, q_j}^{(\infty)}(y)$;
   - on $y > K_{q_j} + 1$: $E_v^{(A,B)}(0) + (1 - L_v)(y - K_{q_j} - 1) \le E_v^{(\infty)}(0) + (1 - L_v)(y - K_{q_j} - 1) = \phi_{v, q_j}^{(\infty)}(y)$.
   Since $\phi_{v, q_j}^{(\infty)}$ is nondecreasing and nonnegative and $Y_j^{(\mathrm{fin})} \le Y_{q_j}^{(\infty)}$ pathwise, $\mathbb{E}[\phi_{v, q_j}^{(\infty)}(Y_j^{(\mathrm{fin})})] \le \mathbb{E}[\phi_{v, q_j}^{(\infty)}(Y_{q_j}^{(\infty)})]$. Since $\sum_{e=1}^{e_j} \frac{\gamma_{q_j}}{q_j^e} = \frac{\gamma_{q_j}}{q_j - 1}(1 - q_j^{-e_j}) < \mathrm{fac}_{q_j}$ and every stage term for $p \in \mathcal{P}_{\mathrm{ext}} \setminus \{7\}$ is $\ge 0$, replacing the finite sum over $j \in \{1, \dots, m - 1\}$ by the infinite sum over all $p \in \mathcal{P}_{\mathrm{ext}} \setminus \{7\}$ conservatively upper-bounds BOTH $J_{\mathrm{base}}(S)$ and $F_v(S)$ (regardless of whether $P_{\max}(S)$ lies below $B_{\mathrm{head}}$, in $(B_{\mathrm{head}}, N_{\mathrm{cut}}]$, or above $N_{\mathrm{cut}}$!). $\square$

---

## 3. Stage-by-Stage DP Induction Invariant, Pathwise Coupling, and Non-Convexity Resolution (`7 ≤ p ≤ 60,000`)

Let $G = (g_0, g_1, \dots, g_{R-1})$ be the strictly increasing integer grid constructed in `CLAIM_V7_BLIND.txt` L39–42 (`exact_up_to = 256`, `max_val = 2,000,000`, `ratio = 101/100`):
$$R = 1{,}140, \qquad g_j = j + 1 \text{ for } 0 \le j \le 255, \qquad g_{256} = 259, \qquad g_{\max} := g_{1139} = 2{,}008{,}436 > B_{\mathrm{head}} = 60{,}000.$$
Define the upward grid-clamping map $\mathrm{clamp}_G : \{1, \dots, g_{\max}\} \to G$ by $\mathrm{clamp}_G(x) := \min\{g \in G : g \ge x\}$. Note that for $1 \le x \le 256$, $g_{x-1} = x = \mathrm{clamp}_G(x)$, and for $256 < x \le g_{\max}$, `bisect_left(G, x)` returns the exact index $i$ with $g_i = \mathrm{clamp}_G(x) \ge x$.

For $t \in \{0, 1, \dots, 6052\}$ indexing the head primes $p_0 = 7, p_1 = 17, \dots, p_{6051} = 59{,}999$ (`|P_head| = 6,052`), define three objects right **before** processing prime $p_t$:
1. **Unbounded exact-rational law $\mu_t := \mathrm{Law}(Y_t)$** on $\mathbb{Z}_{\ge 1}$, where $Y_0 := 1$ and $Y_{t+1} := Y_t \cdot M_{p_t}$ (so $Y_t = Y_{p_t}^{(\infty)}$).
2. **Grid-clamped coupled law $\hat{\mu}_t := \mathrm{Law}(\tilde{Y}_t)$** on $G$, where $\tilde{Y}_0 := 1$ and $\tilde{Y}_{t+1} := T_{p_t}(\tilde{Y}_t, M_{p_t})$ using the **same** independent multiplier $M_{p_t}$ and the deterministic transition map ($a_c(p) := 20$ for $p \le 100$, $10$ for $100 < p \le 2000$, $6$ for $p > 2000$):
   $$T_p(g, m) \;:=\; \begin{cases} \mathrm{clamp}_G(g \cdot m) & \text{if } m \le a_c(p) \text{ and } g \cdot m \le g_{\max}, \\ g_{\max} & \text{if } m > a_c(p) \text{ or } g \cdot m > g_{\max}. \end{cases}$$
3. **Scale-$S = 10^{30}$ integer DP state $(\texttt{prob}_t[0..R-1],\ \texttt{M3}_t)$** maintained by `CLAIM_V7_BLIND.txt` Step 4 (initialized at $t = 0$ with $\texttt{prob}_0[0] = S$, $\texttt{prob}_0[j] = 0$ for $j \ge 1$, and $\texttt{M3}_0 = S$).

### Theorem 3.1 (Pathwise Coupling Invariant Across First, Interior, Last Grid Points and `ac`-Cutoff)

For every stage $t \in \{0, 1, \dots, 6052\}$, the coupled pair $(Y_t, \tilde{Y}_t)$ satisfies **deterministically on every sample path**:
$$\tilde{Y}_t \;\in\; G \qquad \text{and} \qquad \min(Y_t, g_{\max}) \;\le\; \tilde{Y}_t \;\le\; g_{\max}.$$
In particular:
- on $\{Y_t \le g_{\max}\}$, we have $Y_t \le \tilde{Y}_t \le g_{\max}$; and
- on $\{Y_t > g_{\max}\}$, we have $\tilde{Y}_t = g_{\max}$ (exact equality!).

Moreover, $g_{\max}$ is an **absorbing state** of $T_p$: $T_p(g_{\max}, m) = g_{\max}$ for every $p$ and every $m \ge 1$.

*Proof (Induction on $t$).*
- **Base ($t = 0$):** $\tilde{Y}_0 = 1 = g_0 = \min(1, g_{\max}) = \min(Y_0, g_{\max})$.
- **Absorbing property at last grid point $g_{\max}$:** For any $m \ge 1$, if $m = 1$ then $g_{\max} \cdot 1 = g_{\max} \le g_{\max}$ and $\mathrm{clamp}_G(g_{\max}) = g_{\max}$; if $m \ge 2$ then $g_{\max} \cdot m > g_{\max}$ so $T_p(g_{\max}, m) = g_{\max}$.
- **Inductive step ($t \to t + 1$):** Assume $\min(Y_t, g_{\max}) \le \tilde{Y}_t \le g_{\max}$, and let $m = M_{p_t} \ge 1$.
  - **Case 1 ($m > a_c(p_t)$ — the `ac`-cutoff dump `rem` into $g_{\max}$):** Then $\tilde{Y}_{t+1} = T_{p_t}(\tilde{Y}_t, m) = g_{\max} \ge \min(Y_{t+1}, g_{\max})$ immediately (whether $Y_{t+1} \le g_{\max}$ or $Y_{t+1} > g_{\max}$!). And at every later stage $t' > t$, the absorbing property keeps $\tilde{Y}_{t'} = g_{\max} \ge \min(Y_{t'}, g_{\max})$.
  - **Case 2 ($m \le a_c(p_t)$ and $\tilde{Y}_t \cdot m > g_{\max}$ — last-grid-point overflow):** Then $\tilde{Y}_{t+1} = g_{\max} \ge \min(Y_{t+1}, g_{\max})$ immediately.
  - **Case 3 ($m \le a_c(p_t)$ and $\tilde{Y}_t \cdot m \le g_{\max}$ — first & interior grid points):**
    - Subcase 3a ($Y_t > g_{\max}$): By induction hypothesis $\tilde{Y}_t \ge \min(Y_t, g_{\max}) = g_{\max}$, so $\tilde{Y}_t = g_{\max}$. Since $\tilde{Y}_t \cdot m \le g_{\max}$ and $m \ge 1$, we must have $m = 1$, hence $\tilde{Y}_{t+1} = \mathrm{clamp}_G(g_{\max}) = g_{\max} = \min(Y_t \cdot 1, g_{\max}) = \min(Y_{t+1}, g_{\max})$.
    - Subcase 3b ($Y_t \le g_{\max}$): By induction hypothesis $\tilde{Y}_t \ge Y_t$, so $\tilde{Y}_t \cdot m \ge Y_t \cdot m = Y_{t+1}$. Since $\tilde{Y}_t \cdot m \le g_{\max}$:
      - at the first grid point ($\tilde{Y}_t \cdot m = 1$): $\mathrm{clamp}_G(1) = g_0 = 1 = Y_{t+1}$;
      - on exact interior ($1 \le \tilde{Y}_t \cdot m \le 256$): $\mathrm{clamp}_G(\tilde{Y}_t \cdot m) = \tilde{Y}_t \cdot m \ge Y_{t+1}$;
      - on geometric interior ($256 < \tilde{Y}_t \cdot m \le g_{\max}$): `bisect_left(G, \tilde{Y}_t \cdot m)` returns the smallest $g \in G$ with $g \ge \tilde{Y}_t \cdot m$, so $\tilde{Y}_{t+1} \ge \tilde{Y}_t \cdot m \ge Y_{t+1} = \min(Y_{t+1}, g_{\max})$.
This completes the induction. $\square$

---

### Lemma 3.2 (Componentwise Integer `prob_t` Dominance and Exact Cubic-Moment Invariant `M3_t`)

For every stage $t \in \{0, 1, \dots, 6052\}$ (and for `M3`, through the entire tail loop up to $p_{1077865} = 16{,}777{,}213$):
1. **Componentwise probability dominance:**
   $$\forall j \in \{0, \dots, R - 1\}, \qquad \frac{\texttt{prob}_t[j]}{S} \;\ge\; \hat{\mu}_t(\{g_j\}) = \mathbb{P}(\tilde{Y}_t = g_j) \;\ge\; 0.$$
   *(Note: $\sum_j \texttt{prob}_t[j]$ slightly exceeds $S$ due to upward `ceil_div` rounding — e.g. after 4 stages $p \in \{7, 17, 19, 23\}$, $\sum_j \texttt{prob}_4[j] = S + 10{,}280$. We NEVER rely on $\sum_j \texttt{prob}_t[j] = S$; componentwise dominance $\ge$ suffices because every evaluated weight in Step 4 is nonnegative!)*
2. **Cubic-moment dominance (with ZERO `ac`-cutoff and ZERO $g_{\max}$ truncation):**
   $$\frac{\texttt{M3}_t}{S} \;\ge\; \mathbb{E}\!\left[Y_t^3\right] \;=\; \prod_{\substack{q \in \mathcal{P}_{\mathrm{ext}} \\ q < p_t}} \left(1 + \gamma_q \frac{7q^2 - 2q + 1}{(q - 1)^3}\right).$$

*Proof.*
1. At $t = 0$, $\texttt{prob}_0[0]/S = 1 = \hat{\mu}_0(\{g_0\})$ and $\texttt{prob}_0[j]/S = 0 = \hat{\mu}_0(\{g_j\})$ for $j \ge 1$. At step $t \to t + 1$, let $a_c = a_c(p_t)$. For $a \in \{0, \dots, a_c - 1\}$, $\texttt{kp}_a = \mathbb{P}(M_{p_t} = 1 + a)$ equals $1 - \gamma_{p_t}/p_t > 0$ ($a = 0$) and $\gamma_{p_t}/p_t^a - \gamma_{p_t}/p_t^{a+1} > 0$ ($1 \le a < a_c$) since $1 < \gamma_{p_t} < p_t$; and the residual $\texttt{rem} = \gamma_{p_t}/p_t^{a_c} = \mathbb{P}(M_{p_t} \ge 1 + a_c) > 0$. By independence of $M_{p_t}$ and $\tilde{Y}_t$,
   $$\mathbb{P}(\tilde{Y}_{t+1} = g_k) = \sum_{j = 0}^{R - 1} \mathbb{P}(\tilde{Y}_t = g_j) \left(\sum_{\substack{0 \le a < a_c \\ T_{p_t}(g_j, 1+a) = g_k}} \texttt{kp}_a \;+\; \mathbf{1}_{k = R - 1}\,\texttt{rem}\right).$$
   By induction hypothesis $\texttt{prob}_t[j] \ge S\,\mathbb{P}(\tilde{Y}_t = g_j)$, and for every nonnegative integer $n$ and positive integer $d$, $\texttt{ceil\_div}(n, d) = \lceil n / d \rceil \ge n / d$. Summing nonnegative terms in `CLAIM_V7_BLIND.txt` L275–279 yields $\texttt{prob}_{t+1}[k] \ge S\,\mathbb{P}(\tilde{Y}_{t+1} = g_k)$ for every $k \in \{0, \dots, R - 1\}$.
2. By independence of $\{M_q\}$, $\mathbb{E}[Y_{t+1}^3] = \mathbb{E}[Y_t^3]\cdot\mathbb{E}[M_{p_t}^3]$. By Abel summation,
   $$\mathbb{E}[M_p^3] = 1 + \sum_{a = 1}^{\infty} \bigl((1 + a)^3 - a^3\bigr)\,\mathbb{P}(M_p \ge 1 + a) = 1 + \gamma_p \sum_{a = 1}^{\infty} \frac{3a^2 + 3a + 1}{p^a} = 1 + \gamma_p\,\frac{7p^2 - 2p + 1}{(p - 1)^3},$$
   matching `CLAIM_V7_BLIND.txt` L272 (`p <= B_head`) and L287 (`p > B_head`, $\gamma_p = 2$) identically. Since $\texttt{M3}_0 = S = S\,\mathbb{E}[Y_0^3]$ and each update applies `ceil_div` with positive rational factor $\texttt{e3\_fac}$, induction yields $\texttt{M3}_t \ge S\,\mathbb{E}[Y_t^3]$ at every prime stage. $\square$

---

### Theorem 3.3 (Soundness of Stage-$p$ Head Evaluations for $p = 7$ and $17 \le p \le 60{,}000$)

Let $\Delta\texttt{head\_J\_base}_p$ and $\Delta\texttt{head\_loss\_v}[v]_p$ denote the integer increments added at prime $p \in P_{\mathrm{head}}$ in `CLAIM_V7_BLIND.txt` L230–270. Then:
1. **At stage $p = 7$ ($t = 0$, $Y_7 \equiv 1$, $K_7 = 3$, $\mathrm{fac}_7 = \frac{1}{3}$):**
   $$\Delta\texttt{head\_J\_base}_7 = 0 = S\cdot\mathrm{fac}_7\,\mathbb{E}[(1 - 4)_+], \qquad \frac{\Delta\texttt{head\_loss\_v}[v]_7}{S} \;\ge\; \frac{\gamma_7}{6}\,\mathrm{Stage7}_v(K_7) \quad (\forall v \in \{0, \dots, 298\}).$$
2. **At every head stage $p = p_t \in [17, 60{,}000]$ ($1 \le t \le 6051$):**
   $$\frac{\Delta\texttt{head\_J\_base}_p}{S} \;\ge\; \mathrm{fac}_p\,\mathbb{E}\!\left[\bigl(Y_t - (K_p + 1)\bigr)_+\right], \qquad \frac{\Delta\texttt{head\_loss\_v}[v]_p}{S} \;\ge\; \mathrm{fac}_p\,\mathbb{E}\!\left[\phi_{v, p}^{(\infty)}(Y_t)\right] \quad (\forall v).$$

*Proof.*
1. **Stage $p = 7$:** Deterministic $Y_7 = 1$ with $K_7 = 3 \ge 0$ gives $(Y_7 - (K_7 + 1))_+ = 0$. For the 297 Case-2 endpoints (`use_secant7 = True`), `sec_int = ceil_div(S * sec_fr.num, sec_fr.den) >= S * secantStage7_v(K_7)`, so `ceil_div(Fn * sec_int, Fd) >= S * (gam_7 / 6) * secantStage7_v(K_7)`. For Cases 0 & 1 (`use_secant7 = False`), $K_7 = 3 \le 400$ has `rem_t = 0`, so `ex_7 = exc_int[v][3] >= S * E_v^{(\infty)}(3)` and `ceil_div(Fn * ex_7, Fd) >= S * (gam_7 / 6) * E_v^{(\infty)}(K_7)`.

2. **Stages $17 \le p = p_t \le 60{,}000$:**
   - **Step A (Pathwise split into clamped grid + overflow compensation):**
     By Step 1 Assertion 2 (`CLAIM_V7_BLIND.txt` L47), $g_{\max} = 2{,}008{,}436 > B_{\mathrm{head}} = 60{,}000 \ge p$. Since $\delta_p < 1 - \frac{1}{p}$, we have $K_p + 1 = (p - 1)\delta_p + 1 < p < g_{\max}$. Now compare $Y_t \in \mathbb{Z}_{\ge 1}$ with $\tilde{Y}_t \in G$ on every sample path using Theorem 3.1:
     - **On $\{Y_t \le g_{\max}\}$:** $Y_t \le \tilde{Y}_t$. By monotonicity of $y \mapsto (y - (K_p + 1))_+$ and of $\phi_{v, p}^{(\infty)}(y)$ (Lemma 2.3(2)):
       $$(Y_t - (K_p + 1))_+ \;\le\; (\tilde{Y}_t - (K_p + 1))_+, \qquad \phi_{v, p}^{(\infty)}(Y_t) \;\le\; \phi_{v, p}^{(\infty)}(\tilde{Y}_t).$$
     - **On $\{Y_t > g_{\max}\}$:** Since $Y_t \in \mathbb{Z}$, $Y_t \ge g_{\max} + 1 > g_{\max} > K_p + 1$, and by Theorem 3.1 $\tilde{Y}_t = g_{\max} > K_p + 1$. Using Lemma 2.3(1) on both $Y_t$ and $\tilde{Y}_t$:
       $$(Y_t - (K_p + 1))_+ - (\tilde{Y}_t - (K_p + 1))_+ \;=\; Y_t - g_{\max} \;<\; Y_t \;=\; \frac{Y_t^3}{Y_t^2} \;\le\; \frac{Y_t^3}{(g_{\max} + 1)^2},$$
       $$\phi_{v, p}^{(\infty)}(Y_t) - \phi_{v, p}^{(\infty)}(\tilde{Y}_t) \;=\; (1 - L_v)(Y_t - g_{\max}) \;<\; (1 - L_v)\,\frac{Y_t^3}{(g_{\max} + 1)^2}$$
       (using $1 - L_v > 0$, Lemma 2.2(d)).
     Taking expectations over both events gives:
     $$\mathbb{E}\!\left[(Y_t - (K_p + 1))_+\right] \;\le\; \mathbb{E}\!\left[(\tilde{Y}_t - (K_p + 1))_+\right] + \frac{\mathbb{E}[Y_t^3]}{(g_{\max} + 1)^2},$$
     $$\mathbb{E}\!\left[\phi_{v, p}^{(\infty)}(Y_t)\right] \;\le\; \mathbb{E}\!\left[\phi_{v, p}^{(\infty)}(\tilde{Y}_t)\right] + (1 - L_v)\,\frac{\mathbb{E}[Y_t^3]}{(g_{\max} + 1)^2}.$$

   - **Step B (Pointwise majorization at every $g_j \in G$ — handling the $t = 400$ switch):**
     Write $K_p = K_n / K_d$ ($K_d > 0$) and $\texttt{kp\_plus\_1\_n} = K_n + K_d$. Partition $G$ into $G_{\le} := \{g_j \in G : g_j K_d \le K_n + K_d\}$ and $G_{>} := \{g_j \in G : g_j K_d > K_n + K_d\}$.
     - For $g_j \in G_{\le}$: $t_j := K_p + 1 - g_j = t_n / K_d \ge 0$, where $t_n = K_n + K_d - g_j K_d \ge 0$.
       - If $t_n \le 400 K_d$ ($0 \le t_j \le 400$): with $k, \mathrm{rem}_t = \mathrm{divmod}(t_n, K_d)$, Lemma 2.2(c) and $\texttt{exc\_int}[v][k] \ge S\,E_v^{(\infty)}(k)$ give
         $$\texttt{ex\_j} \;\ge\; S\,E_v^{(\infty)}(t_j) \;=\; S\,\phi_{v, p}^{(\infty)}(g_j) \;\ge\; 0.$$
       - If $t_n > 400 K_d$ ($t_j > 400 > 0$): Lemma 2.2(c) and $\texttt{e3\_0\_int} \ge S\,e_{3,0}$ give
         $$\texttt{ex\_hi} = \left\lceil \frac{4\,\texttt{e3\_0\_int}\,K_d^2}{27\,t_n^2} \right\rceil \;\ge\; S\,\frac{4 e_{3,0}}{27 t_j^2} \;\ge\; S\,E_v^{(\infty)}(t_j) \;=\; S\,\phi_{v, p}^{(\infty)}(g_j) \;\ge\; 0.$$
       *(Crucial remark: Although $\mathrm{eval}_{\mathrm{V7}}(g_j)$ drops discontinuously when $t_j$ crosses $400$ from above — since the cubic Markov bound at $t_j = 400^+$ is looser than the exact excess at $t_j = 400$ — we NEVER require $\mathrm{eval}_{\mathrm{V7}}$ to be monotone! Monotonicity was applied ONLY to the true continuous functional $\phi_{v,p}^{(\infty)}$ in Step A, and Step B applies pure pointwise majorization $\phi_{v,p}^{(\infty)}(g_j) \le \mathrm{eval}_{\mathrm{V7}}(g_j)/S$ at each individual grid point $g_j \in G$!)*
     - For $g_j \in G_{>}$: $g_j K_d - (K_n + K_d) > 0$, so by Lemma 2.3(1):
       $$\phi_{v, p}^{(\infty)}(g_j) = E_v^{(\infty)}(0) + (1 - L_v)\,\frac{g_j K_d - (K_n + K_d)}{K_d}.$$

   - **Step C (Combining with Lemma 3.2 componentwise dominance and `ceil_div`):**
     By Lemma 3.2(1), $\texttt{prob}_t[j] \ge S\,\hat{\mu}_t(\{g_j\}) \ge 0$ for every $j$. Multiplying by the nonnegative pointwise upper bounds of Step B and summing over $j$:
     - $\texttt{sum\_px\_lo}[v] + \texttt{sum\_px\_hi} \ge S^2 \sum_{g_j \in G_{\le}} \hat{\mu}_t(\{g_j\})\,\phi_{v, p}^{(\infty)}(g_j)$,
     - $\texttt{prob\_neg\_sum} \cdot \texttt{exc\_int}[v][0] \ge S^2 \sum_{g_j \in G_{>}} \hat{\mu}_t(\{g_j\})\,E_v^{(\infty)}(0)$,
     - $\texttt{jb\_num\_sum} \ge S K_d\,\mathbb{E}[(\tilde{Y}_t - (K_p + 1))_+]$, and
     - $\texttt{M3}_t \ge S\,\mathbb{E}[Y_t^3]$ (Lemma 3.2(2)).
     Since $F_n, F_d, K_d, L_{d,v}, S, (g_{\max}+1)^2 > 0$ and $L_{d,v} - L_{n,v} > 0$ (Lemma 2.2(d)), applying `ceil_div` to each of the 2 terms of `head_J_base` (L265) and the 4 terms of `head_loss_v[v]` (L267–270) preserves all inequalities in the conservative ($\ge$) direction. $\square$

---

## 4. Complete Line-by-Line Directed-Rounding Audit Table (`CLAIM_V7_BLIND.txt`)

Every single rounding, truncation, clamping, and assertion step in `CLAIM_V7_BLIND.txt` is audited below. **Verdict: 0 non-conservative rounding or clamping gaps found.**

| `CLAIM_V7_BLIND.txt` Lines | Quantity / Operation | True Mathematical Target | Direction Required | Direction Implemented | Audit Verdict |
|---|---|---|---|---|---|
| L37 | `ceil_div(n, d) = -((-n) // d)` ($d > 0$) | $\lceil n/d \rceil$ | $\ge n/d$ | Exact integer ceiling for all $n \in \mathbb{Z}, d > 0$ | **SOUND** |
| L39–42 | Grid `G`: `1..256`, then `ceil_div(cur*101, 100)` up to `g_max = 2,008,436` | Strictly increasing grid with $g_0 = 1$, $g_{255}=256$, $g_{\max} > B_{\mathrm{head}}$ | $g_0 = 1$, strict monotonicity, $g_{\max} > B_{\mathrm{head}}$ | Verified: $R = 1140$, $g_{\max} = 2{,}008{,}436 > 60{,}000$ | **SOUND** |
| L44–51 | Step 1 Assertions 1–5 | $N_{\mathrm{cut}} = 2^{24}$, $g_{\max} > B_{\mathrm{head}}$, $(\frac{3520}{3449})^{64} \le \frac{37}{10}$, $f(N_{\mathrm{cut}}) \le \frac{142}{10}$, submodularity margins | Exact integer / rational inequalities | All 5 independently verified in exact $\mathbb{Q}$ (§5 & §6) | **SOUND** |
| L55–77 | Helper 2A: `e3_0`, `e3_0_int`, `exc_c0_fr`, `exc_c1_fr` | Exact $E_v^{(\infty)}(k)$ ($k \le 401$), $e_{3,0} = \frac{1308194947}{5702400}$ | `e3_0_int >= S * e3_0`, `e3_c0, e3_c1 <= e3_0` | Exact `Fraction` (zero dropped mass for $m \le 400$); `ceil_div` upward | **SOUND** |
| L84–102 | Helper 2B: `max_L_subcase_exact` | Exact $L_v \in \mathbb{Q}$ (`cell45LHSubA/B`) | Exact `Fraction`; `cov[i][j] < 1`; `L_v < 1` | Exact `Fraction`; `max_cov = 2/3 < 1`; `max L_v = 1645/2673 < 1` (see Seam S7) | **SOUND** |
| L104–161 | Helper 2C: `M_br0`, `E1_br0`, `E3_br0`, `exc[0..401]`, `exc_int` | Exact $M_{\mathrm{br},v}$, $E_{1,v}^{(\infty)}$, $E_{3,v}^{(\infty)}$, $E_v^{(\infty)}(k)$ | `exc_int >= S * exc`, `E3_br0 <= e3_0`, `M_br0 >= 1 - L_v` | Exact `Fraction` (zero dropped mass for $m \le 400$); `ceil_div` upward; assertions verified on 299/299 | **SOUND** |
| L163–192 | Helper 2D: `secant_stage7_Q` | Exact `secantStage7` (Flight 9 L634–645) | Exact `Fraction` | Bit-for-bit identical to Flight 9 `secantStage7` (Lemma 2.2(f)) | **SOUND** |
| L234–237 | `p = 7` (`use_secant7 = True`): `sec_int`, `head_loss_v` | $S \cdot \frac{\gamma_7}{6}\,\mathrm{secantStage7}_v(K_7)$ | $\ge$ | Double `ceil_div` upward (`Fn, Fd > 0`) | **SOUND** |
| L238–244 | `p = 7` (`use_secant7 = False`): `ex_7`, `head_loss_v` | $S \cdot \frac{\gamma_7}{6}\,E_v^{(\infty)}(K_7)$ | $\ge$ | Exact $K_7 = 3 \le 400$; `ceil_div` upward | **SOUND** |
| L251–257 | `G[j] * Kd <= kp_plus_1_n` & `t_n <= 400*Kd`: `ex_j`, `sum_px_lo` | $S \cdot E_v^{(\infty)}(K_p + 1 - g_j)$ | $\ge$ | Convex combination with `Kd - rem_t > 0`, `rem_t > 0`, `ceil_div` upward | **SOUND** |
| L258–260 | `t_n > 400*Kd`: `ex_hi`, `sum_px_hi` | $S \cdot \frac{4 e_{3,0}}{27 t_j^2} \ge S \cdot E_v^{(\infty)}(t_j)$ | $\ge$ | AM-GM bound + `e3_0_int >= S*e3_0` + `ceil_div` upward | **SOUND** |
| L261–265 | `G[j] * Kd > kp_plus_1_n`: `jb_num_sum`, `head_J_base` | $S \cdot \mathrm{fac}_p \bigl(\mathbb{E}[(\tilde{Y}_t - K_p - 1)_+] + \frac{\mathbb{E}[Y_t^3]}{(g_{\max}+1)^2}\bigr)$ | $\ge$ | Every factor $> 0$; `ceil_div` upward (Theorem 3.3) | **SOUND** |
| L266–270 | `head_loss_v[v]` (4 summed `ceil_div` terms) | $S \cdot \mathrm{fac}_p\,\mathbb{E}[\phi_{v, p}^{(\infty)}(Y_t)]$ | $\ge$ | $\frac{L_{d,v} - L_{n,v}}{L_{d,v}} = 1 - L_v \ge \frac{1028}{2673} > 0$ (reduced integer `Ld_v - Ln_v >= 5 > 0`, Case 0 = `272`, Case 1 = `452`); all 4 terms $\ge 0$ & `ceil_div` upward (Theorem 3.3) | **SOUND** |
| L272 | `M3` update (`p <= B_head`) | $S \cdot \mathbb{E}[Y_{t+1}^3]$ | $\ge$ | Exact cubic jump factor; `ceil_div` upward (Lemma 3.2(2)) | **SOUND** |
| L273–280 | `prob` transition (`bisect_left`, `ac` cutoff `rem` $\to g_{\max}$) | `prob_{t+1}[k] >= S * P(\tilde{Y}_{t+1} = g_k)` | Componentwise $\ge$ + pathwise $\tilde{Y}_{t+1} \ge \min(Y_{t+1}, g_{\max})$ | `bisect_left` rounds UP in $Y$; `vn > g_max` and `rem` go to absorbing $g_{\max}$; `ceil_div` upward (Theorem 3.1, Lemma 3.2(1)) | **SOUND** |
| L282–287 | Tail loop (`60,013 <= p <= 16,777,213`): `tail_Y`, `tail_X`, `tail_J_base`, `M3` | Stage-$p$ cubic Markov bounds with $\gamma_p = 2, \theta = \frac{1}{20}$ | $\ge$ | `1 - L_v - M_br0 <= 0`, `M_br0 <= 1`, `K_p + 1 > K_p`, `ceil_div` upward (§5.2) | **SOUND** |
| L291–294 | Analytic tail (`p >= 16,777,259`): `term_Y`, `term_J_base`, `term_X` | $\sum_{p > 2^{24}} (\text{tail bounds})$ | $\ge$ | RS1962 Thm 2 `(3.3)–(3.4)` dyadic sum + telescoping `16/27` + `ceil_div` upward (§5.3–5.5) | **SOUND** |
| L295–298 | `J_base_int`, `tail_tot`, `OBJ_v` | $S \cdot \mathcal{J}_{\mathrm{base}}$, $S \cdot \mathcal{F}_v$ | $\ge$ | `ceil_div(S*Ln_v, Ld_v) >= S*L_v`; sums of conservative upper bounds | **SOUND** |

> **Implementation note on the two blind verifiers:** Arm 1 (`codex_v7_verifier.py` L566–604) uses a bit-packed lane class `PackedExcess` whose lane bit width `ebits + max(shift, mass_bound.bit_length()) + 3` is sized dynamically without overflow, while Arm 2 (`gemini_blind_v7_verifier.py`) evaluates every endpoint directly in unpacked arbitrary-precision Python `int`. Both implementations agree bit-for-bit on all `31/31` computed scale-$10^{30}$ integers and all `6/6` extremal vertices.

---

## 5. Exact Finite-Prime vs. Analytic Tail Boundary ($N_{\mathrm{cut}} = 2^{24}$) and Rosser–Schoenfeld (1962) Dyadic Proof

### 5.1 Exact Prime Partition Boundaries

Direct prime sieving up to $N_{\mathrm{cut}} = 2^{24} = 16{,}777{,}216$ (independently verified in [verify_link2_rs1962_and_boundary.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/verify_link2_rs1962_and_boundary.py)) establishes the exact partition of $\mathcal{P}_{\mathrm{ext}} = \{p \text{ prime} : p \ge 7,\ p \notin \{11, 13\}\}$:

| Regime | Interval | First Prime | Last Prime | Prime Count | Evaluation Method |
|---|---|---:|---:|---:|---|
| Head DP (`P_head`) | $[7, 60{,}000] \setminus \{11, 13\}$ | `7` | `59,999` | `6,052` | Exact stage-7 secant + shared $Y$-DP (§3) |
| Finite Tail (`P_tail`) | $(60{,}000, 16{,}777{,}216]$ | `60,013` | `16,777,213` | `1,071,814` | Exact per-prime cubic Markov loop (§5.2) |
| Analytic Tail | $(16{,}777{,}216, \infty)$ | `16,777,259` | $\infty$ | $\infty$ | RS1962 Thm 2 `(3.3)–(3.4)` dyadic sum + telescoping (§5.3–5.5) |

Exact consistency check: $\pi(2^{24}) = 1{,}077{,}871$; excluding $\{2, 3, 5, 11, 13\}$ leaves $|\mathcal{P}_{\mathrm{ext}} \cap [1, 2^{24}]| = 1{,}077{,}866 = 6{,}052 + 1{,}071{,}814$. The gap at $N_{\mathrm{cut}} = 2^{24}$ has **zero missing or double-counted primes**: $16{,}777{,}213$ is the exact largest prime $\le 2^{24}$, and $16{,}777{,}259$ is the exact smallest prime $> 2^{24}$ (all integers in $[16{,}777{,}214, 16{,}777{,}258]$ are composite).

---

### 5.2 Per-Prime Tail Bound ($p > B_{\mathrm{head}} = 60{,}000$, $\gamma_p = 2$, $\theta = \frac{1}{20}$)

For every prime $p > B_{\mathrm{head}}$, $\gamma_p = 2$, $\delta_p = \frac{1}{2}$, $K_p = \frac{p - 1}{2}$, and $\mathrm{fac}_p = \frac{2}{p - 1}$.

1. **Bound on the `J_base` term:** Since $K_p + 1 > K_p > 0$, AM-GM ($(y - a)_+ \le \frac{4}{27 a^2} y^3$, Lemma 2.2(c)) yields
   $$\mathrm{fac}_p\,\mathbb{E}\!\left[\bigl(Y_p^{(\infty)} - (K_p + 1)\bigr)_+\right] \;\le\; \frac{2}{p - 1}\,\mathbb{E}\!\left[\bigl(Y_p^{(\infty)} - K_p\bigr)_+\right] \;\le\; \frac{2}{p - 1}\cdot\frac{4}{27((p - 1)/2)^2}\,\mathbb{E}\!\left[(Y_p^{(\infty)})^3\right] \;=\; \frac{32}{27(p - 1)^3}\,\mathbb{E}\!\left[(Y_p^{(\infty)})^3\right].$$
2. **Bound on the endpoint functional $\phi_{v, p}^{(\infty)}(Y_p^{(\infty)})$ (and why `tail_J_base` / `term_J_base` do NOT enter `OBJ_v`):**
   By Lemma 2.2(d), $1 - L_v - M_{\mathrm{br},v} \le -\frac{241}{990} < 0$ for every Case-2 endpoint and $1 - L_c - 1 = -L_c < 0$ for Cases 0 & 1. Hence $(1 - L_v - M_{\mathrm{br},v})(Y_p^{(\infty)} - (K_p + 1))_+ \le 0$ and can be dropped conservatively:
   $$\phi_{v, p}^{(\infty)}(Y_p^{(\infty)}) \;\le\; E_v^{(\infty)}\!\bigl(K_p + 1 - Y_p^{(\infty)}\bigr) \;=\; \int \bigl(X + Y_p^{(\infty)} - (K_p + 1)\bigr)_+\,d\mu_v^{(\infty)}(X).$$
   Since $K_p + 1 > K_p = \theta K_p + (1 - \theta) K_p$ and $(u + w)_+ \le u_+ + w_+$,
   $$\bigl(X + Y_p^{(\infty)} - (K_p + 1)\bigr)_+ \;\le\; (X - \theta K_p)_+ + \bigl(Y_p^{(\infty)} - (1 - \theta) K_p\bigr)_+.$$
   Integrating against $\mu_v^{(\infty)}$ — using **total mass $M_{\mathrm{br},v} \le 1$** and **cubic moment $E_{3,v}^{(\infty)} \le e_{3,0}$** (Lemma 2.2(d)) — and applying AM-GM to each term gives:
   $$\mathrm{fac}_p\,\mathbb{E}\!\left[\phi_{v, p}^{(\infty)}(Y_p^{(\infty)})\right] \;\le\; \frac{32}{27(1 - \theta)^2 (p - 1)^3}\,\mathbb{E}\!\left[(Y_p^{(\infty)})^3\right] \;+\; \frac{32 e_{3,0}}{27\theta^2 (p - 1)^3}.$$

Summing over $p \in P_{\mathrm{tail}}$ ($60{,}013 \le p \le 16{,}777{,}213$) with $\texttt{M3} \ge S\,\mathbb{E}[(Y_p^{(\infty)})^3]$ (Lemma 3.2(2)), $\texttt{e3\_0\_int} \ge S\,e_{3,0}$, and `ceil_div` proves that `tail_Y`, `tail_X`, and `tail_J_base` (`CLAIM_V7_BLIND.txt` L284–286) satisfy:
$$\frac{\texttt{tail\_J\_base}}{S} \;\ge\; \sum_{p \in P_{\mathrm{tail}}} \mathrm{fac}_p\,\mathbb{E}\!\left[(Y_p^{(\infty)} - K_p - 1)_+\right], \qquad \frac{\texttt{tail\_Y} + \texttt{tail\_X}}{S} \;\ge\; \sum_{p \in P_{\mathrm{tail}}} \mathrm{fac}_p\,\mathbb{E}\!\left[\phi_{v, p}^{(\infty)}(Y_p^{(\infty)})\right] \quad (\forall v).$$

---

### 5.3 Exact Dyadic Prime-Counting Bound from Rosser–Schoenfeld (1962)

We prove $\pi(2^{k+1}) - \pi(2^k) < \frac{2 \cdot 2^k}{k}$ for **every integer $k \ge 24$** using **Rosser & Schoenfeld (1962)**, *Approximate formulas for some functions of prime numbers*, *Illinois J. Math.* 6(1): 64–94, p. 69 (DOI: `10.1215/ijm/1255631807`), which establishes:
- **Theorem 2 `(3.3)`:** $\displaystyle \frac{x}{\ln x - \frac{1}{2}} < \pi(x)$ for all $x \ge 67$.
- **Theorem 2 `(3.4)`:** $\displaystyle \pi(x) < \frac{x}{\ln x - \frac{3}{2}}$ for all $x > e^{3/2} \approx 4.482$.
- **Theorem 1 `(3.2)`:** $\displaystyle \pi(x) < \frac{x}{\ln x}\left(1 + \frac{3}{2\ln x}\right)$ for all $x > 1$.
- **Corollary 1 `(3.5)`:** $\displaystyle \frac{x}{\ln x} < \pi(x)$ for all $x \ge 17$.

**Step 1 (Elementary exact rational lower bound on $\ln 2$).**
By the strictly positive power series $\ln 2 = \ln\!\frac{1 + 1/3}{1 - 1/3} = 2\sum_{m = 0}^{\infty} \frac{1}{(2m + 1) 3^{2m + 1}}$, truncating at $m = 0, \dots, 4$ gives the elementary rational lower bound:
$$\ln 2 \;>\; 2\left(\frac{1}{3} + \frac{1}{3\cdot 3^3} + \frac{1}{5\cdot 3^5} + \frac{1}{7\cdot 3^7} + \frac{1}{9\cdot 3^9}\right) \;=\; \frac{4{,}297{,}606}{6{,}200{,}145} \;>\; \frac{693}{1000} \;=\; 0.693.$$

**Step 2 (Uniform bound for ALL $k \ge 24$ from Theorem 2 `(3.3)–(3.4)` ONLY).**
For every $k \ge 24$, we have $2^{k+1} > 2^k \ge 2^{24} \ge 67 > e^{3/2}$. By `(3.4)` at $x = 2^{k+1}$ and `(3.3)` at $x = 2^k$ (noting $\frac{1}{k\ln 2 - 1/2} > \frac{1}{k\ln 2}$):
$$\pi(2^{k+1}) - \pi(2^k) \;<\; \frac{2 \cdot 2^k}{(k + 1)\ln 2 - \frac{3}{2}} - \frac{2^k}{k\ln 2}.$$
Write $(k + 1)\ln 2 - \frac{3}{2} = k\ln 2\left(1 - \frac{3/2 - \ln 2}{k\ln 2}\right)$. Since $\ln 2 > \frac{693}{1000}$ and $k \ge 24$:
$$\frac{\frac{3}{2} - \ln 2}{k\ln 2} \;<\; \frac{\frac{3}{2} - \frac{693}{1000}}{24 \cdot \frac{693}{1000}} \;=\; \frac{807}{16{,}632} \;<\; 1.$$
Therefore, for **every** $k \ge 24$:
$$\frac{\pi(2^{k+1}) - \pi(2^k)}{2^k / k} \;<\; \frac{1}{\ln 2}\left(\frac{2}{1 - \frac{807}{16{,}632}} - 1\right) \;<\; \frac{1000}{693}\left(\frac{2 \cdot 16{,}632}{15{,}825} - 1\right) \;=\; \frac{232{,}520}{146{,}223} \;\approx\; 1.590174 \;<\; 2.$$

*(Alternative corroboration via Theorem 1 `(3.2)` + Corollary 1 `(3.5)`: $\frac{\pi(2^{k+1}) - \pi(2^k)}{2^k/k} < \frac{1}{\ln 2}\bigl(\frac{2k}{k+1} - 1 + \frac{3k}{(k+1)^2 \ln 2}\bigr) < \frac{1}{\ln 2}\bigl(1 + \frac{3/\ln 2 - 2}{k + 1}\bigr) \le \frac{252{,}520}{160{,}083} \approx 1.577432 < 2$ for all $k \ge 24$. Note that Corollary 1 `(3.6)` with `1.25506` is NOT used and is insufficient here, giving $> 2.03$ at $k = 24$.)*

**Independent zero-citation elementary proof (Erdős binomial check, valid for ALL $k \ge 1$):**
For $n := 2^k$, every prime $p \in (n, 2n]$ divides $(2n)!$ and is coprime to $n!$, hence divides $\binom{2n}{n}$. Therefore
$$2^{k(\pi(2^{k+1}) - \pi(2^k))} \;=\; n^{\pi(2n) - \pi(n)} \;<\; \prod_{n < p \le 2n} p \;\le\; \binom{2n}{n} \;<\; (1 + 1)^{2n} \;=\; 2^{2 \cdot 2^k},$$
so taking $\log_2$ immediately gives $\pi(2^{k+1}) - \pi(2^k) < \frac{2 \cdot 2^k}{k}$ for every $k \ge 1$, with zero dependence on any external prime-counting theorem!

---

### 5.4 Dyadic Cubic-Moment Growth & Geometric Summation (`term_Y`, `term_J_base`)

Define $M_3(x) := \prod_{\substack{q \in \mathcal{P}_{\mathrm{ext}} \\ q \le x}} \mathbb{E}[M_q^3]$. At the end of Step 4 (`CLAIM_V7_BLIND.txt` L287), after processing $p = 16{,}777{,}213$ (the last prime $\le N_{\mathrm{cut}} = 2^{24}$), Lemma 3.2(2) gives $\texttt{M3}_{\mathrm{final}} \ge S \cdot M_3(2^{24})$.

1. **Strict monotonicity of the cubic-moment coefficient:**
   For $q > 1$, let $t := \frac{1}{q - 1} > 0$ (so $q = 1 + t^{-1}$). Exact algebraic expansion yields:
   $$f(q) \;:=\; \frac{2(7q^2 - 2q + 1) q}{(q - 1)^3} \;=\; 2\bigl(7 + 19t + 18t^2 + 6t^3\bigr).$$
   Because every polynomial coefficient is strictly positive, $f(q)$ is **strictly decreasing** on $(1, \infty)$. By Step 1 Assertion 4 (`CLAIM_V7_BLIND.txt` L49):
   $$\forall q > N_{\mathrm{cut}} = 2^{24}, \qquad f(q) \;<\; f(N_{\mathrm{cut}}) \;\approx\; 14.000002265 \;\le\; \frac{142}{10} \;=\; \frac{71}{5}.$$

2. **Dyadic block growth bound $M_3(2^{j+1}) / M_3(2^j) \le \frac{37}{10}$ ($\forall j \ge 24$):**
   For any $j \ge 24$ and any prime $q \in I_j := (2^j, 2^{j+1}]$, we have $q > 2^j \ge N_{\mathrm{cut}}$ and $1 + u \le e^u$:
   $$\mathbb{E}[M_q^3] \;=\; 1 + \frac{f(q)}{q} \;<\; \exp\!\left(\frac{71}{5 \cdot 2^j}\right).$$
   Multiplying over all $\pi(2^{j+1}) - \pi(2^j) < \frac{2 \cdot 2^j}{j}$ primes in $I_j$ (§5.3):
   $$\frac{M_3(2^{j+1})}{M_3(2^j)} \;<\; \exp\!\left(\frac{2 \cdot 2^j}{j} \cdot \frac{71}{5 \cdot 2^j}\right) \;=\; \exp\!\left(\frac{142}{5 j}\right) \;\le\; \exp\!\left(\frac{142}{5 \cdot 24}\right) \;=\; \exp\!\left(\frac{71}{60}\right) \;<\; \exp\!\left(\frac{71}{55}\right).$$
   Using $e^{-u} \ge 1 - u > 0$ at $u := \frac{71}{55 \cdot 64} = \frac{71}{3520} \in (0, 1)$, raising to the $-64$-th power reverses the inequality, and Step 1 Assertion 3 (`CLAIM_V7_BLIND.txt` L48) gives:
   $$\frac{M_3(2^{j+1})}{M_3(2^j)} \;<\; \exp\!\left(\frac{71}{55}\right) \;=\; \left(e^{-71/3520}\right)^{-64} \;\le\; \left(1 - \frac{71}{3520}\right)^{-64} \;=\; \left(\frac{3520}{3449}\right)^{64} \;\approx\; 3.6843936 \;\le\; \frac{37}{10}.$$
   By induction over $j = 24, \dots, k$, for every $k \ge 24$:
   $$M_3(2^{k+1}) \;\le\; M_3(2^{24}) \cdot \left(\frac{37}{10}\right)^{k - 23}.$$

3. **Exact geometric summation across dyadic blocks $I_k = (2^k, 2^{k+1}]$ ($k \ge 24$):**
   For every prime $p \in I_k$, since $p$ is an integer strictly greater than $2^k$, we have **$p - 1 \ge 2^k$**, and since $\mathbb{E}[M_q^3] > 1$, $\mathbb{E}[(Y_p^{(\infty)})^3] < M_3(2^{k+1})$. Thus:
   $$U_k \;:=\; \sum_{p \in I_k} \frac{\mathbb{E}[(Y_p^{(\infty)})^3]}{(p - 1)^3} \;\le\; \bigl(\pi(2^{k+1}) - \pi(2^k)\bigr)\,\frac{M_3(2^{k+1})}{2^{3k}} \;<\; \frac{2 \cdot 2^k}{k}\,\frac{M_3(2^{24})\,(37/10)^{k-23}}{2^{3k}} \;\le\; \frac{2}{24}\,\frac{37}{10}\,\frac{M_3(2^{24})}{N_{\mathrm{cut}}^2}\left(\frac{37}{40}\right)^{k - 24},$$
   where we used $\frac{2^k}{2^{3k}} = 2^{-2k} = N_{\mathrm{cut}}^{-2} \cdot 4^{-(k-24)}$, $\frac{1}{k} \le \frac{1}{24}$, and $\frac{37}{10}\cdot\frac{1}{4} = \frac{37}{40} < 1$. Summing the convergent geometric series ($\sum_{r=0}^{\infty} (37/40)^r = \frac{40}{3}$):
   $$\sum_{p > N_{\mathrm{cut}}} \frac{\mathbb{E}[(Y_p^{(\infty)})^3]}{(p - 1)^3} \;=\; \sum_{k = 24}^{\infty} U_k \;<\; \frac{37 \cdot 2 \cdot 40}{10 \cdot 24 \cdot 3}\,\frac{M_3(2^{24})}{N_{\mathrm{cut}}^2}.$$
   Multiplying by $\frac{32}{27(1 - \theta)^2}$ (for `term_Y`) and $\frac{32}{27}$ (for `term_J_base`), substituting $\texttt{M3}_{\mathrm{final}} \ge S \cdot M_3(2^{24})$, and taking `ceil_div` reproduces `CLAIM_V7_BLIND.txt` L291–292 **symbol for symbol**!

---

### 5.5 Exact Telescoping Bound (`term_X`) — Zero RS1962 Dependency

Every prime $p > N_{\mathrm{cut}}$ produces a distinct integer $m = p - 1 \ge N_{\mathrm{cut}}$. Since $(m - 1)m(m + 1) = m^3 - m < m^3$ for all $m \ge 2$, elementary telescoping gives:
$$\sum_{p > N_{\mathrm{cut}}} \frac{1}{(p - 1)^3} \;<\; \sum_{m = N_{\mathrm{cut}}}^{\infty} \frac{1}{m^3} \;<\; \sum_{m = N_{\mathrm{cut}}}^{\infty} \frac{1}{(m - 1)m(m + 1)} \;=\; \frac{1}{2} \sum_{m = N_{\mathrm{cut}}}^{\infty} \left(\frac{1}{(m - 1)m} - \frac{1}{m(m + 1)}\right) \;=\; \frac{1}{2(N_{\mathrm{cut}} - 1)N_{\mathrm{cut}}}.$$
Multiplying by $\frac{32 e_{3,0}}{27 \theta^2}$ gives
$$\sum_{p > N_{\mathrm{cut}}} \frac{32 e_{3,0}}{27\theta^2(p - 1)^3} \;<\; \frac{16 e_{3,0}}{27\theta^2(N_{\mathrm{cut}} - 1)N_{\mathrm{cut}}} \;=\; \texttt{term\_X\_fr},$$
and `term_X = ceil_div(S * term_X_fr.num, term_X_fr.den)` (`CLAIM_V7_BLIND.txt` L293–294) is strictly conservative.

---

### 5.6 Assembly of Proof of Statement A and Certified Slack Summary

Combining Lemma 2.1, Lemma 2.2, Lemma 2.3, Theorem 3.3, and §§5.2–5.5 with the mutual-blind `CHECKED` outputs of `cert_v7_tau3/`:
1. **Base bound $J_{\mathrm{base}}(S) < 1$ (required by Flight 9 Clause 4d, L942):**
   $$J_{\mathrm{base}}(S) \;\le\; \mathcal{J}_{\mathrm{base}} \;\le\; \frac{\texttt{head\_J\_base} + \texttt{tail\_J\_base} + \texttt{term\_J\_base}}{10^{30}} \;=\; \frac{\texttt{J\_base\_int}}{10^{30}} \;=\; \frac{38{,}434{,}464{,}942{,}598{,}974{,}059{,}898{,}199{,}667}{10^{30}} \;\approx\; 0.03843446 \;<\; 1$$
   (slack $+0.9615655$).
2. **All 299 endpoints bounded (`All299EndpointsLe`, Flight 9 Clause 4d, L944–945):**
   For every $v \in \{0, \dots, 298\}$,
   $$F_v(S) \;\le\; \mathcal{F}_v \;\le\; \frac{\texttt{OBJ\_v}}{10^{30}} \;\le\; \frac{\texttt{OBJ\_int}}{10^{30}} \;=\; \frac{998{,}034{,}104{,}229{,}335{,}431{,}741{,}396{,}364{,}127}{10^{30}} \;\approx\; 0.99803410 \;<\; 1$$
   (slack $+1.96589577 \times 10^{-3}$).
3. **Closure via Flight 9 Clause 4d + Flight 8 Clause 4:**
   Applying Flight 9 `Thm14Full299EndpointReductionProp` Clause 4d (L933–947, `LEAN`) with `pyDPBound := OBJ_int / 10^30 < 1` gives `∃ hne, coupledMasterSum4 ... ≤ OBJ_int / 10^30 < 1`. By Lemma 2.1 (and the `Fin 4` isomorphism of Seam S2), this yields `HeadDistortionClosed (headTuple35 {11, 13}) S`. Applying Flight 8 `ConcreteGshEquivAndEdgeForcingProp` (L992–999, `LEAN`) immediately yields an exact repeated $\{3, 5, 11, 13\}$-free mixed cofactor $d$ and a concrete avoiding edge `SharedModPrimeEdge S q₁ q₂` with $q_1, q_2 \notin \{3, 5, 11, 13\}$. This completes the proof of **Statement A**. $\square$

| Component (`cert_v7_tau3`, `CHECKED`) | Exact Scale-$10^{30}$ Integer | Approximate Value |
|---|---:|---:|
| `head_J_base` | `38056970751695901163012321414` | `0.03805697` |
| `tail_J_base` (`60,013..16,777,213`) | `321915682249220414516929830` | `0.00032192` |
| `term_J_base` (`>= 16,777,259`) | `55578508653852482368948423` | `0.00005558` |
| **`J_base_int`** (`< 10^30`) | **`38434464942598974059898199667`** | **`0.03843446`** |
| `tail_Y` (`60,013..16,777,213`) | `356693276730438132428672147` | `0.00035669` |
| `tail_X` (`60,013..16,777,213`) | `1308394038408488616682466` | `0.00000131` |
| `term_Y` (`>= 16,777,259`) | `61582835073520756087477477` | `0.00006158` |
| `term_X` (`>= 16,777,259`) | `193192931777265171624` | `1.93 × 10^-10` |
| `M3_final` (at $N_{\mathrm{cut}} = 2^{24}$) | `3210711267936095662217336100644897275887` | `3.21071127 × 10^9` |
| `SubA` max (81 endpoints) | `991689432355580541105877985427` | `0.99168943` |
| `SubB_w4_15` max (108 endpoints, overall worst) | `998034104229335431741396364127` | `0.99803410` |
| `SubB_w0` max (108 endpoints) | `947400578630547371067565314370` | `0.94740058` |
| `Case1` (1 endpoint) | `948619454238263098727764374305` | `0.94861945` |
| `Case0` (1 endpoint) | `737751921959316661138272579204` | `0.73775192` |
| **`OBJ_int`** (`< 10^30`, slack `+0.0019659`) | **`998034104229335431741396364127`** | **`0.99803410`** |

---

## 6. Independent Executable Sanity-Check Receipts

Two zero-float (`int` and `fractions.Fraction`) sanity scripts independently corroborate every auxiliary numerical identity, boundary prime, endpoint invariant, and coupling property used in this proof:

1. **[verify_link2_rs1962_and_boundary.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/verify_link2_rs1962_and_boundary.py)** (exit code `0`):
   - Verified boundary primes at `B_head = 60,000` (`59,999` / `60,013`) and `N_cut = 2^24` (`16,777,213` / `16,777,259`), exact counts `|P_head| = 6,052`, `|P_tail| = 1,071,814`, `|P_ext| = 1,077,866`, $\pi(2^{24}) = 1{,}077{,}871$.
   - Verified grid $G$: `R = 1,140`, `G[0] = 1`, `G[255] = 256`, `G[256] = 259`, `g_max = 2,008,436`.
   - Verified Step 1 Assertions 3–4 and exact bit-for-bit match of `term_Y`, `term_J_base`, `term_X` against `codex_v7_receipt.json`.
2. **[verify_link2_invariants_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/verify_link2_invariants_exact.py)** (exit code `0`):
   - Verified all `6,052` rows of `schedules_v7.json` (`sched[7] = 2`, `K_7 = 3`, $1 < \gamma_p < p$, `max_kd = 457`).
   - Verified all `299/299` endpoints: exact multiset identity between Flight 9's `sVert4`/`sVert3` and `CLAIM_V7_BLIND.txt`'s `verts_s_4`/`verts_s_3`; $L_v \in [\frac{1283}{4950}, \frac{1645}{2673}] < 1$; $M_{\mathrm{br},v} \in [\frac{1723}{2673}, 1] \le 1$; $\min(M_{\mathrm{br},v} - (1 - L_v)) = \frac{241}{990}$; $\max \mathrm{cov} = \frac{2}{3}$; $E_{3,v}^{(\infty)} \le e_{3,0} = \frac{1308194947}{5702400}$.
   - Verified `84/84` finite-`(A, B)` monotonicity and exact negative-$t$ cancellation checks (`(3,1) <= (5,3) <= (7,4) <= ∞`).
   - Verified 4-stage exact-$\mathbb{Q}$ pathwise coupling, first-order stochastic dominance, and componentwise `prob_t[j]/S >= P(\tilde{Y}_t = g_j)` dominance through $p \in \{7, 17, 19, 23\}$.
   - Verified exact rational RS1962 dyadic proof for all $k \ge 24$: $\frac{232{,}520}{146{,}223} < 2$ via Theorem 2 `(3.3)–(3.4)` and $\frac{252{,}520}{160{,}083} < 2$ via Theorem 1 `(3.2)` + Corollary 1 `(3.5)`, using $\ln 2 > \frac{4{,}297{,}606}{6{,}200{,}145} > \frac{693}{1000}$.
   - Verified `gridQ == mod3LevelWt / primeLevelWt` bit-for-bit on all 4 `s`-vertices and all $p \in \{3, 5, 11, 13\}$, plus `secantTailUnif == TAIL_UNIF_Q < 6e-7`.

### Referee Checklist (for `@critic` and Strict-Blind Second-Family OpenAI `gpt-6.2-astra` Referee)
1. **Statement A vs. Statement B separation:** Verify Statement A depends ONLY on Flights 8–9 (`LEAN`), Link 2, and `cert_v7_tau3/` (`CHECKED`), with zero leakage from `MEASURED` V4/V6 heads.
2. **Lemma 2.1–2.3 (`S -> \mathcal{F}_v`):** Check finite-depth `(A, B)` total-mass conservation, monotonicity in `(A, B)`, negative-$t$ cancellation of $M_{\mathrm{br},v}$, and `e`-sum collapse.
3. **Theorem 3.1–3.3 (DP invariant without convexity):** Check pathwise inequality $\min(Y_t, g_{\max}) \le \tilde{Y}_t \le g_{\max}$ across first/interior/last grid points and `ac`-cutoff dump, overflow compensation via $g_{\max} > B_{\mathrm{head}} \ge p > K_p + 1$, non-monotonicity of `eval_V7` at $t = 400$ resolved by pointwise majorization, and sign $1 - L_v > 0$.
4. **Section 4 table:** Verify zero non-conservative rounding directions across all `ceil_div` calls in `CLAIM_V7_BLIND.txt` L37–298.
5. **Section 5 (Tail & RS1962):** Verify prime boundary `16,777,213` / `16,777,259`, Rosser–Schoenfeld (1962) p. 69 Theorem 2 `(3.3)–(3.4)` exact constants, $p - 1 \ge 2^k$, positive-coefficient Laurent monotonicity of $f(q)$, Step 1 Assertions 3–4, geometric ratio $\frac{37}{40}$, and telescoping `16/27`.
