# Link 2 Bridge Proof: Lean 4 Flight 10 (`F20261205SquarefreeAllStageSecant`) to the Scale-$10^{30}$ Finite-Model Specification (`cert_v9_squarefree/`, Theorem XV — All-Depth Forced Squarefree Repeated $\{3, 5\}$-Free Mixed Cofactor)

> **Canonical Proof-Loop Status & Scope (`filed: none`):**
> - **Flight 10 (`F20261205SquarefreeAllStageSecant`, `E7.squarefree_all_stage_secant`):** `Target.lean` (`a11224bb...`) + `Challenge.lean` (`d7851031...`) cleared local Lean `v4.34.0` compilation and blind OpenAI `gpt-6.2-astra` fidelity audit (`SOUND_NONVACUOUS`, `issues: []`). `Solution.lean` is pending pre-proof audit and Hyper-V Ubuntu Judge 9/9 seal (currently `OPEN` / `CLAIMED` until Flight 10 achieves `LEAN`).
> - **`cert_v9_squarefree/` finite-model computation (`CLAIM_V9_SQUAREFREE_BLIND.txt`, `schedules_v9.json`):** treated **purely parametrically** in this document via the hypothesis $\texttt{OBJ\_int} < 10^{30} \wedge \texttt{J\_base\_int} < 10^{30}$ (zero scale-$10^{30}$ DP outputs were computed, and zero V9 Arm 1 or Arm 2 receipt files exist or were read).
> - **This Link 2 Bridge (Theorem XV-Link2 below):** `CLAIMED` (pending internal `@critic` audit, Flight 10 `LEAN` seal, mutual-blind two-family `CHECKED` parity on `cert_v9_squarefree/`, and strict-blind step-by-step cross-family proof review).
> - **Zero cross-flight Lean import seam:** Unlike Flights 8–9, Flight 10 is **completely self-contained** in a single Lean file (`Target.lean` L1–1071) proving the full Link-1 chain `CoversAllInt S ∧ DistinctOddModuliGtOne S ∧ J_base_stage < 1 ∧ All11EndpointsLe ... pyDPBound ∧ pyDPBound < 1 → HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S ∧ HasRepeatedSquarefreeMixed35FreeCofactor S` directly inside Clause 4c (L928–951).
> - **Erdős Problem #7:** `OPEN`.

---

## 0. Sealed Read-Only Source Artifact Inventory

All Lean definitions and proposition signatures cited below are taken verbatim from `F20261205SquarefreeAllStageSecant/Target.lean` (L1–1071).

| Artifact | Status | Bytes | SHA-256 |
|---|---|---:|---|
| Flight 10 `Target.lean` (`F20261205SquarefreeAllStageSecant`) | `SOUND_NONVACUOUS` (target spec; pending `Solution.lean` `LEAN` seal) | 57,633 | `a11224bb30886cecd4f745a66855335b774579a486fbe179626b96485af86e47` |
| Flight 10 `Challenge.lean` (`F20261205SquarefreeAllStageSecant`) | target stub | 160 | `d7851031b3391b4b661df15e3206628e6d50256fa7536f402fbab6c078995efe` |
| `CLAIM_V9_SQUAREFREE_BLIND.txt` (neutral V9 spec, patched `#189`→`#190`→`#192`) | blind spec | 18,294 | `a64208c32459d26b81541892ee6261d7fcc12f41a1fb12578ce9b9948eb55ec5` |
| `schedules_v9.json` (`V9_THM15_SQFREE_35` pure-integer schedule) | blind input | 271,152 | `b321be33a7c5b989bc4fd288adfd6395e7f02db65803a7928314252ba81062b2` |
| `LINK2_DP_AND_TAIL_PROOF.md` (sealed RS1962 / binomial reference §§5.3–5.5) | `PROVED (computer-assisted)` | 75,063 | `eb698ff319c03a22bf8bbc59973d716b24eb7449365f0ea9ee4b56628205b3e4` |

> **Pre-blind soundness audit catches (resolved in `a64208c3...` BEFORE V9 blind arms launched):** Pre-blind auditing of the initial draft against Flight 10 Clause 4c identified three items, all resolved in `a64208c3...` (`#189`→`#190`→`#192`): (i) on the boundary interval $[K_{\mathrm{sec}}, K_{\mathrm{sec}} + 1) = [12, 13)$, a uniform per-cell selector `useSec j u : Bool` requires `tab_fr[v][K_sec] = max(secant_35_Q(..., Fr(K_sec)), exc_box[K_sec])` (L142) so that both $[11, 12)$ (`useSec = true`) and $[12, 13)$ (`useSec = false`) are simultaneously conservative across all 9 Case-2 endpoints; (ii) Step 1 Assertion 3 (L51) explicitly asserts `0 < K_sec < max_k`, `YSF_MAX > B_head`, `FOUR_R_MAX > 4 * B_head`, `A_M >= 3 and B5_M >= 1`, and `A_max_ext >= 10`; and (iii) Step 3 explicitly specifies `use_secant_p7[v]`, unified monotonicity assertions, and upward `tab_int[v][k] = ceil_div(...)` across **all `11` endpoints** (L140–150), while Step 5 asserts `M3_sf <= M3` (L230) before substituting `M3` into `term_sf` and `term_J_base` — making every finite precondition self-contained inside `CLAIM_V9_SQUAREFREE_BLIND.txt` with zero external aux dependency.

---

## 1. Parametric Main Theorem (Theorem XV) and Interface Alignment Audit

Let `OBJ_int` and `J_base_int` denote the deterministic scale-$S = 10^{30}$ integers defined by `CLAIM_V9_SQUAREFREE_BLIND.txt` (`a64208c3...`) on `schedules_v9.json` (`b321be33...`) for `"V9_THM15_SQFREE_35"` (primary mode).

### Theorem XV-Link2 (Parametric End-to-End Squarefree Repeated Cofactor Theorem)

**Theorem XV (`CLAIMED`, purely parametric in Flight 10 `SquarefreeAllStageSecantProp` and the V9 scale-$10^{30}$ outputs).**
Assume:
1. Flight 10's specification `SquarefreeAllStageSecantProp` (`Target.lean` L964–968) holds; and
2. The deterministic zero-float computation specified in `CLAIM_V9_SQUAREFREE_BLIND.txt` (`a64208c3...`) on `schedules_v9.json` (`b321be33...`) passes all assertions and satisfies
   $$\texttt{OBJ\_int} \;<\; 10^{30} \qquad \text{and} \qquad \texttt{J\_base\_int} \;<\; 10^{30}. \tag{$\star_{\mathrm{V9}}$}$$

Then for **every** finite distinct-odd-moduli covering system $S : \mathrm{Finset}\ \mathrm{Row}$ (`CoversAllInt S ∧ DistinctOddModuliGtOne S`) and valid head exponent vector $H : \mathrm{Fin}\ 2 \to \mathbb{N}$ ($H(0) := \max(2, \max_{c \in S} v_3(c.2))$, $H(1) := \max(1, \max_{c \in S} v_5(c.2))$):
1. `HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S` holds (`Target.lean` L317–324): on some live $\{3, 5\}$-fibre $x \in G_{35}$, there exists a squarefree $\{3, 5\}$-free mixed cofactor $d$ ($\mu^2(d) = 1$, $\gcd(15, d) = 1$, $\omega(d) \ge 2$) with two active $\{3, 5\}$-smooth multiples in $S$ covering distinct residue classes mod $d$; and
2. `HasRepeatedSquarefreeMixed35FreeCofactor S` holds (`Target.lean` L307–312): unconditionally and coordinate-freely, there exists $d \ge 77 = 7 \cdot 11$ with $\gcd(15, d) = 1$, $\mathrm{Squarefree}\ d$, at least two distinct prime factors $q_1, q_2 \ge 7$, and two rows $c_1, c_2 \in S$ of distinct $\{3, 5\}$-smooth multiples $c_i.2 = h_i d$ covering distinct residue classes mod $d$ ($d \nmid c_1.1 - c_2.1$).

---

### 1.1 Exact Flight 10 <-> `CLAIM_V9_SQUAREFREE_BLIND.txt` Alignment & Seam Audit

Every interface boundary between Flight 10 `Target.lean` (`a11224bb...`) and `CLAIM_V9_SQUAREFREE_BLIND.txt` (`a64208c3...`) is audited below (zero cross-flight Lean import seam exists because Flight 10 is self-contained):

| # | Interface Boundary | Resolution |
|---|---|---|
| **V9-S1** | Canonical stage decomposition `(H, qAt, eAt, m, δ, G)` including `m = 0` and `k ≥ m`, plus refined `UnitGrid`s covering `a_lim(q)` | **CLOSED (Lemma 2.1):** Enumerate all primes $\mathcal{P}_{\ge 7} = \{q_0 < q_1 < \cdots\}$ (`qAt k = q_k`, `0 < qAt k` for all $k \in \mathbb{N}$); set `m = |{q ∈ P_≥7 : q ≤ P_max(S)}| ≥ 0` (`m = 0` trivially gives `J_base = 0 < 1` and `All11EndpointsLe ... (1/3) < 1`); refine each `G j i` to cover `stageCap qAt δ i a` for all $a \in \{0, \dots, \max(e_i, a_{\mathrm{lim}}(q_i))\}$, making the clamped DP state $(\tilde{Y}_{\mathrm{sf}}(u), \tilde{R}(u))$ a deterministic function of cell `u`. |
| **V9-S2** | Uniform per-cell selector `useSec : ∀ j, (∀ i < j, Fin (G j i).m) → Bool` at the `K_sec = 12` boundary | **CLOSED (Lemma 2.1 & Lemma 3.3):** Define `useSec 0 u := true` (at $q_0 = 7$), `useSec j u := (\tilde{A}_j(u) > K_{q_j} \vee \tilde{t}_j(u) < K_{\mathrm{sec}})` for $11 \le q_j \le B_{\mathrm{head}}$, and `useSec j u := false` for $q_j > B_{\mathrm{head}}$. Because `tab_fr[v][K_sec] = max(secant35(K_sec), exc_box[K_sec])` (`CLAIM_V9` L142), linear interpolation on $[11, 12)$ (`useSec = true`) AND on $[12, 13)$ (`useSec = false`) are simultaneously conservative across all 9 Case-2 endpoints! |
| **V9-S3** | Vertex indexing: Flight 10 `sVert3` vs. `CLAIM_V9` `verts_s_3` | **CLOSED (Lemma 2.2(d)):** Flight 10 `sVert3` halves cells `0` (`v_R`) and `3` (`v_B`), while `CLAIM_V9` halves cells `2` (`v_R`) and `4` (`v_B`). Exact equality via branch-preserving permutations $(0\ 2)$ and $(3\ 4)$ (Flight 10 Clause 3c, L876–881). |
| **V9-S4** | Finite-depth `(A, B)` in Flight 10 `branchExp35`/`unshrunkHeadExp35` vs. infinite-depth `exc_box`/`exc_c0`/`exc_c1` in `CLAIM_V9` | **CLOSED (Lemma 2.2(a)–(c)):** Monotonicity in `(A, B)`, exact mass conservation `M_br` (`1` for Cases 0–1) yielding exact negative-$t$ affine law, exact `secant_35_Q == secant35` match (`135/135` checked across all 9 endpoints and $t \in \{0..13, K_7\}$), and AM-GM cubic Markov for $t > 400$. |
| **V9-S5** | 2D `(Y_sf, 4*R)` grid clamping (`FOUR_R`, `R_MULT`, `a_lim` dump) & overflow term `ov_M3_int` | **CLOSED (Theorems 3.1–3.3):** Exact pathwise invariant $\tilde{Y}_{\mathrm{sf}} = \min(Y_{\mathrm{sf}}, \texttt{YSF\_MAX})$ and $\min(R, R_{\max}) \le \tilde{R} \le R_{\max}$, plus `YSF_MAX > B_head` and `R_max > B_head` (Step 1 Assertion 3, L51) forcing `useSec = true` across the entire overflow event $E_{\mathrm{ov}}$. |
| **V9-S6** | Zero-subtraction pure-positive tail `[16, 79, 5]` (`p > B_head`) & RS1962/binomial terminal tail (`p > 2^24`) | **CLOSED (§4 & §5):** Dropping $-(M_{\mathrm{br}} - (1 - L_v))(A - K_p)_+ \le 0$ (`M_br >= 1 - L_v`), 3-way threshold split $\alpha_1 + \alpha_2 + \alpha_3 = 1$, $(1 + Y/p)^3 \le 4(1 + Y^3/p^3)$, and RS1962 Thm 2 `(3.3)–(3.4)` + Erdős binomial corroboration. |

---

## 2. Canonical Flight 10 Instantiation and Infinite-Depth Head Model Reduction

Fix any finite $S : \mathrm{Finset}\ \mathrm{Row}$ satisfying `CoversAllInt S ∧ DistinctOddModuliGtOne S`. Let $B_{\mathrm{head}} := 200{,}000$, $N_{\mathrm{cut}} := 2^{24} = 16{,}777{,}216$, $S_{\mathrm{scale}} := 10^{30}$, $\mathrm{max\_k} := 400$, $K_{\mathrm{sec}} := 12$, $(A_M, B_{5,M}) := (18, 12)$, $K_{\mathrm{max,sf}} := 24$ ($\texttt{YSF\_MAX} = 2^{23} = 8{,}388{,}608$), $A_{\mathrm{max,ext}} := 14$, and tail split $(\alpha_1, \alpha_2, \alpha_3) := (\frac{a_{1,p}}{100}, \frac{a_{2,p}}{100}, \frac{a_{3,p}}{100}) = (\frac{16}{100}, \frac{79}{100}, \frac{5}{100})$.

Enumerate all primes $p \ge 7$ in strictly increasing order as $\mathcal{P}_{\ge 7} = \{q_0 < q_1 < q_2 < \cdots\}$ (so $q_0 = 7$, $q_1 = 11$, $q_{17980} = 199{,}999$, $q_{17981} = 200{,}003$, $q_{1077867} = 16{,}777{,}213$, $q_{1077868} = 16{,}777{,}259$). For every $k \in \mathbb{N}$, define the rational schedule from `schedules_v9.json`:
$$\gamma_k := \begin{cases} \texttt{sched}[q_k] \in (1, q_k) & \text{if } q_k \le B_{\mathrm{head}}, \\ 2 & \text{if } q_k > B_{\mathrm{head}}, \end{cases} \qquad \delta_k := 1 - \frac{1}{\gamma_k} \in \left(0, 1 - \frac{1}{q_k}\right), \qquad K_{q_k} := (q_k - 1)\delta_k > 0, \qquad \mathrm{fac}_{q_k} := \frac{\gamma_k}{q_k - 1} > 0.$$
Define $a_{\mathrm{lim}}(p) := A_{\mathrm{max,ext}}$ ($= 14$) if $p \le 20$, $10$ if $20 < p \le 200$, $7$ if $200 < p \le 2{,}000$, and $5$ if $p > 2{,}000$ (`CLAIM_V9` L209; by Step 1 Assertion 3 L51, $a_{\mathrm{lim}}(p) \le A_{\mathrm{max,ext}}$ for all $p$).

### Lemma 2.1 (Canonical Stage Decomposition, Refined `UnitGrid`s, and Uniform `useSec` Assignment)

Define from $S$:
1. $H(0) := \max(2, \max_{c \in S} v_3(c.2))$, $H(1) := \max(1, \max_{c \in S} v_5(c.2))$, $A := \max(3, H(0))$, $B := \max(1, H(1))$.
2. $P_{\max}(S) := \max(\{1\} \cup \{p \text{ prime} : \exists c \in S,\ p \mid c.2\})$, $m := |\{q \in \mathcal{P}_{\ge 7} : q \le P_{\max}(S)\}| \in \mathbb{N}$, `qAt k := q_k` for **all** $k \in \mathbb{N}$, `eAt k := max(1, max_{c ∈ S} v_{q_k}(c.2))` for $k < m$ and `eAt k := 1` for $k \ge m$.
3. For each $j \in \mathrm{Fin}\ m$ and $i \in \mathrm{Fin}\ j$, set $\bar{e}_i := \max(e_i, a_{\mathrm{lim}}(q_i)) \ge 1$. Since $1 < \gamma_i < q_i$, `stageCap qAt δ i a` (`Target.lean` L472–473) equals $1$ at $a = 0$ and $\gamma_i / q_i^a \in (0, 1)$ for all $a \ge 1$. Define the refined `UnitGrid` $G_{j, i}$ (`Target.lean` L119–124) with $G_{j, i}.m := \bar{e}_i + 1$ and strictly increasing breakpoints
   $$b(0) = 0 \;<\; b(1) = \frac{\gamma_i}{q_i^{\bar{e}_i}} \;<\; b(2) = \frac{\gamma_i}{q_i^{\bar{e}_i - 1}} \;<\; \cdots \;<\; b(\bar{e}_i) = \frac{\gamma_i}{q_i} \;<\; b(\bar{e}_i + 1) = 1.$$

Then:
- `(H, qAt, eAt, m)` satisfies `ValidStageDecomp35 H qAt eAt m S` (`Target.lean` L381–386), including `0 < qAt k` for all $k \in \mathbb{N}$, `∀ k, 0 ≤ δ k ∧ δ k < 1`, and `(G j i).covers (stageCap qAt δ i a)` for **all** $a \in \{0, \dots, e_i\}$ (since $e_i \le \bar{e}_i$).
- *(Boundary case $m = 0$):* If $P_{\max}(S) < 7$, then `extMod qAt eAt 0 = 1`, `ι` is empty, `J_base_stage = 0 < 1`, and every endpoint in `All11EndpointsLe` equals $L_v \le \frac{1}{3} \le \texttt{OBJ\_int} / 10^{30} < 1$ (since `head_loss_v[v] >= 0` and `tail_tot >= 0`, `OBJ_v >= ceil_div(S * Ln_v, Ld_v) >= S * L_v`!), immediately discharging Flight 10 Clause 4c.
- *(Exact coupling between refined grid cell $u$ and infinite-depth multipliers):* On $G_{j, i}$, index $u_i \in \{0, \dots, \bar{e}_i\}$ corresponds to subinterval $(b(u_i), b(u_i + 1)]$ of length $\mathbb{P}(M_{q_i}^{(\bar{e}_i)} = 1 + a_i)$ where $a_i(u_i) := \bar{e}_i - u_i \in \{0, \dots, \bar{e}_i\}$ (so $a_i = \bar{e}_i$ carries the exact full tail mass $\gamma_i / q_i^{\bar{e}_i} = \mathbb{P}(M_{q_i}^{(\infty)} \ge 1 + \bar{e}_i)$). Under `gridProdWeight (G j)`:
  1. `alignedExtSqf qAt δ j (G j) u` (`Target.lean` L476–478) equals $\prod_{i < j} (1 + \mathbf{1}_{a_i \ge 1}) =: Y_{\mathrm{sf}, j}(u)$, which has the **exact infinite-depth law** of $Y_{\mathrm{sf}, j}^{(\infty)}$ (since $1 \le \bar{e}_i$)!
  2. `alignedExtTot qAt eAt δ j (G j) u` (`Target.lean` L481–483) equals $\prod_{i < j} (1 + \min(a_i, e_i)) =: Y_j^{(\mathrm{fin})}(u) \le \prod_{i < j} (1 + a_i) =: Y_j^{(\bar{e})}(u)$, and $Y_j^{(\bar{e})}(u)$ couples pathwise below the infinite-depth product $Y_j^{(\infty)} = \prod_{i < j} M_{q_i}^{(\infty)}$ (agreeing identically whenever $\forall i < j,\; M_{q_i}^{(\infty)} \le \bar{e}_i$, and mapping $a_i \ge a_{\mathrm{lim}}(q_i)$ identically to the `a_lim` cutoff dump since $\bar{e}_i \ge a_{\mathrm{lim}}(q_i)$!).
  3. Consequently, running the deterministic 2D clamping recursion of §3.1 on $(a_0(u_0), \dots, a_{j-1}(u_{j-1}))$ defines a **deterministic** pair $(\tilde{Y}_{\mathrm{sf}, j}(u), \tilde{R}_j(u))$ on every cell $u$ with the **exact** law of the infinite-depth clamped DP state $(\tilde{Y}_{\mathrm{sf}, j}, \tilde{R}_j)$!
  4. Define the **uniform** per-cell selector `useSec j u : Bool` (for Flight 10 Clause 4c, L931):
     $$\texttt{useSec}\ j\ u \;:=\; \begin{cases} \texttt{true} & \text{if } j = 0 \text{ (i.e., } q_0 = 7\text{)}, \\ \bigl(\tilde{A}_j(u) > K_{q_j}\bigr) \vee \bigl(\tilde{t}_j(u) < K_{\mathrm{sec}}\bigr) & \text{if } j \ge 1 \text{ and } q_j \le B_{\mathrm{head}}, \\ \texttt{false} & \text{if } q_j > B_{\mathrm{head}}, \end{cases}$$
     where $\tilde{A}_j(u) := \frac{q_j - 1}{q_j}(\tilde{Y}_{\mathrm{sf}, j}(u) - 1)$, $\tilde{W}_j(u) := \tilde{Y}_{\mathrm{sf}, j}(u)\tilde{R}_j(u) - \tilde{A}_j(u)$, and $\tilde{t}_j(u) := (K_{q_j} - \tilde{A}_j(u)) / \tilde{W}_j(u)$.
- Finally, observe the exact algebraic identities on Flight 10's `sfShiftA`, `sfWeightW`, `sfThreshT`, and `J_base_stage` (L486–501, L941–946):
  $$A_j(u) = \frac{q_j - 1}{q_j}(Y_{\mathrm{sf}, j}(u) - 1), \qquad W_j(u) = Y_j^{(\mathrm{fin})}(u) - A_j(u) \ge 1, \qquad W_j(u)\,\mathrm{hinge}(-t_j(u)) = \mathrm{hinge}\bigl(A_j(u) - K_{q_j}\bigr),$$
  so `J_base_stage` $= \sum_{j = 0}^{m - 1} \mathrm{fac}_{q_j}\,\mathbb{E}\bigl[(A_j(u) - K_{q_j})_+\bigr]$. $\square$

---

### Lemma 2.2 (Infinite-Depth Head Monotonicity, Exact Negative-$t$ Laws, `secant35` Monotonicity & Equality, and Patched Table Majorization)

Index the 11 endpoints of `All11EndpointsLe` (`Target.lean` L735–741) by $v \in \{0, \dots, 10\}$ (`9` Case-2 corners `(sk, k5)` + `Case 1` + `Case 0`), matching `CLAIM_V9` Step 3 (L135–149).

**(a) Finite-`(A, B)` monotonicity & exact total mass:** For every finite $A \ge 3$, $B \ge 1$, every $v \in \{0, \dots, 10\}$, and every $t \in \mathbb{Q}$:
- For Case 2: $\mathrm{branchExp35}\ A\ B\ s\ v_{5R}\ v_{5B}\ t$ has exact total mass $M_{\mathrm{br}, v} = q_R(1 - v_{5R}) + q_B(1 - v_{5B}) \le 1$ (independent of $(A, B)$), is monotonically nondecreasing in $(A, B)$ with limit $E_v^{(\infty)}(t) := \texttt{exc\_box}_v(t)$ (`Helper 2B`), and satisfies $E_v^{(\infty)}(t) = E_v^{(\infty)}(0) + M_{\mathrm{br}, v}(-t)$ for all $t \le 0$.
- For Cases 0 & 1: $\mathrm{unshrunkHeadExp35}\ c_3\ A\ B\ t$ has exact total mass $M_{\mathrm{br}, v} = 1$, is monotonically nondecreasing in $(A, B)$ with limit $E_v^{(\infty)}(t)$ (`Helper 2A`), and satisfies $E_v^{(\infty)}(t) = E_v^{(\infty)}(0) + (-t)$ for all $t \le 0$.
- *(Proof identical to [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Lemma 2.2(a)–(b), specialized to 2 primes $\{3, 5\}$ with $w_0 = 0$; exact negative-$t$ laws are also formalized in Flight 10 Clause 3d, L892–901.)*

**(b) Nonincreasing monotonicity of `secant35` on all of $\mathbb{R}$:** For every valid $(s, v_{5R}, v_{5B})$ (`Mod9CellWeights s`, $0 \le v_{5R}, v_{5B}, v_{5R} + v_{5B} \le 1/3$) and $A_M \ge 3, B_{5,M} \ge 1$, the map $t \mapsto \mathrm{secant35}\ A_M\ B_{5,M}\ s\ v_{5R}\ v_{5B}\ t$ (`Target.lean` L705–712) is **nonincreasing on all of $\mathbb{R}$**.
*Proof.* Every `mod3LevelWt`, `primeLevelWt5`, and `q_br` weight is $\ge 0$ (`qR, qB > qmax > c3/27` and `1 - v5R, 1 - v5B >= 2/3 > 4/15`). In `secant35BaseBox`, $t \mapsto (1 + \mathrm{lv5} - t)_+$ is nonincreasing; in `secant35WBox`, for $M = \mathrm{lv3}\cdot A_0 > 0$,
$$\mathrm{secSlope}(A_0, \mathrm{lv3}, t) = \frac{(A_0 + M - t)_+ - (A_0 - t)_+}{M} = \min\!\left(1,\ \max\!\left(0,\ \frac{A_0 + M - t}{M}\right)\right)$$
is nonincreasing on all of $\mathbb{R}$. Sums and pointwise maxima of nonincreasing functions are nonincreasing, and `secantTailUnif35` is constant in $t$. $\square$

**(c) Exact closed-form moments (`e3_0 == 3317/48`) and exact `secant_35_Q == secant35` match:**
- Abel summation yields $\mathbb{E}[(1 + T_3)^3] = 1 + 2\cdot\frac{58}{8} = \frac{31}{2}$ (at $c_3 = 2$) and $\mathbb{E}[(1 + T_5)^3] = 1 + \frac{4}{3}\cdot\frac{166}{64} = \frac{107}{24}$ (`e3_jump_5 = 83/24`), so $e_{3,0} = \frac{31}{2}\cdot\frac{107}{24} = \frac{3317}{48}$ (`CLAIM_V9` L72). All 11 endpoints satisfy $E_{3,v}^{(\infty)} \le e_{3,0}$ (`CLAIM_V9` L73–74, L88), $0 \le L_v \le \frac{1}{3} < 1$, and $M_{\mathrm{br}, v} - (1 - L_v) \ge \frac{1}{10} > 0$ (also Flight 10 Clause 4d, L954–958).
- Because $0 < c_3/27 < q_{\max} < q_B < q_R$ and $4/15 < 1 - v_{5R}, 1 - v_{5B}$ on all 9 Case-2 corners, `gridQ` (`CLAIM_V9` L107–112) produces the exact same interval weights as `mod3LevelWt` and `primeLevelWt5` (`Target.lean` L668–684), `TAIL_UNIF_Q == secantTailUnif35 A_M B5_M`, and `secant_35_Q == secant35` identically.

**(d) Vertex permutation equivalence (Seam V9-S3):** Flight 10's `sVert3` (`v_none`, cell 0 halved, cell 3 halved; L547–550) maps bijectively onto `CLAIM_V9`'s `verts_s_3` (`v_none`, cell 2 halved, cell 4 halved; L130–132) via branch-preserving permutations $(0\ 2)$ and $(3\ 4)$, under which `secant35`, `branchExp35`, `case2HeadBound35`, and `branchMass35` are invariant (Flight 10 Clause 3c, L876–881).

**(e) Pointwise majorization by the patched `tab_fr` table (`CLAIM_V9` L141–150) under uniform `useSec`:**
For every Case-2 endpoint $v \in \{0, \dots, 8\}$, recall `tab_fr[k] = secant35_v(k)` ($0 \le k \le K_{\mathrm{sec}} - 1$), `tab_fr[K_sec] = max(secant35_v(K_sec), E_v^{(\infty)}(K_sec))`, and `tab_fr[k] = E_v^{(\infty)}(k)` ($K_{\mathrm{sec}} + 1 \le k \le \mathrm{max\_k} + 1$). Let $\widehat{\mathrm{tab}}_v(t)$ denote the piecewise-linear interpolation of `tab_fr` on $[0, \mathrm{max\_k}]$, i.e., $(1 - r)\,\texttt{tab\_fr}[k] + r\,\texttt{tab\_fr}[k + 1]$ for $t = k + r \in [k, k + 1]$. Then:
1. For every $t \in [0, K_{\mathrm{sec}})$ (`useSec = true`): writing $t = k + r$ with $k \in \{0, \dots, K_{\mathrm{sec}} - 1\}$ and $r \in [0, 1)$, Flight 10 Clause 3d (L886–888) gives
   $$\mathrm{secant35}_v(t) \;\le\; (1 - r)\,\mathrm{secant35}_v(k) + r\,\mathrm{secant35}_v(k + 1) \;\le\; (1 - r)\,\texttt{tab\_fr}[k] + r\,\texttt{tab\_fr}[k + 1] \;=\; \widehat{\mathrm{tab}}_v(t),$$
   because $\texttt{tab\_fr}[k] = \mathrm{secant35}_v(k)$ and $\texttt{tab\_fr}[k + 1] \ge \mathrm{secant35}_v(k + 1)$ (exact equality for $k \le K_{\mathrm{sec}} - 2$, and $\max(\mathrm{secant35}_v(K_{\mathrm{sec}}), E_v^{(\infty)}(K_{\mathrm{sec}})) \ge \mathrm{secant35}_v(K_{\mathrm{sec}})$ at $k = K_{\mathrm{sec}} - 1$!).
2. For every $t \in [K_{\mathrm{sec}}, \mathrm{max\_k}]$ (`useSec = false`): writing $t = k + r$ with $k \in \{K_{\mathrm{sec}}, \dots, \mathrm{max\_k}\}$ and $r \in [0, 1)$ ($r = 0$ if $k = \mathrm{max\_k}$), Part (a) and integer-support affinity give
   $$\mathrm{branchExp35}_v(A, B; t) \;\le\; E_v^{(\infty)}(t) \;=\; (1 - r)\,E_v^{(\infty)}(k) + r\,E_v^{(\infty)}(k + 1) \;\le\; (1 - r)\,\texttt{tab\_fr}[k] + r\,\texttt{tab\_fr}[k + 1] \;=\; \widehat{\mathrm{tab}}_v(t),$$
   because $\texttt{tab\_fr}[k] \ge E_v^{(\infty)}(k)$ (at $k = K_{\mathrm{sec}}$, $\max(\mathrm{secant35}_v(K_{\mathrm{sec}}), E_v^{(\infty)}(K_{\mathrm{sec}})) \ge E_v^{(\infty)}(K_{\mathrm{sec}})$; for $k \ge K_{\mathrm{sec}} + 1$, exact equality!) and $\texttt{tab\_fr}[k + 1] = E_v^{(\infty)}(k + 1)$!
3. For every $t > \mathrm{max\_k}$ (`useSec = false`): by AM-GM $(x - t)_+ \le \frac{4}{27 t^2} x^3$, $\mathrm{branchExp35}_v(A, B; t) \le E_v^{(\infty)}(t) \le \frac{4}{27 t^2} E_{3,v}^{(\infty)} \le \frac{4 e_{3,0}}{27 t^2}$.
4. For Cases 0 & 1 ($v \in \{9, 10\}$): `tab_fr[k] = E_v^{(\infty)}(k)` for all $k \in \{0, \dots, \mathrm{max\_k} + 1\}$, so $\mathrm{unshrunkHeadExp35}_v(A, B; t) \le \widehat{\mathrm{tab}}_v(t)$ on $[0, \mathrm{max\_k}]$ and $\le \frac{4 e_{3,0}}{27 t^2}$ for $t > \mathrm{max\_k}$. $\square$

---

## 3. Exact 2D `(Y_sf, 4*R)` Pathwise Coupling, Componentwise Dominance, and Head DP Soundness

Let `FOUR_R` $= [r_0, \dots, r_{N_R - 1}]$ (`CLAIM_V9` L38–41) with $r_0 = 4$, $r_{36} = 40$, $N_R = 255$, $r_{\max} := \texttt{FOUR\_R\_MAX} = 2{,}054{,}165$, and $R_{\max} := r_{\max} / 4 = 513{,}541.25$. Define $\mathrm{clamp}_R : [1, R_{\max}] \to \{r_j / 4 : 0 \le j < N_R\}$ by $\mathrm{clamp}_R(x) := \min\{r_j / 4 : r_j / 4 \ge x\}$. Note that in `R_MULT[a][j]` (L42–45), for $a \ge 2$ we have $\texttt{req} = \lceil r_j(1 + a)/2 \rceil \ge r_j(1 + a)/2$, so `bisect_left(FOUR_R, req)` maps $(r_j / 4)\cdot \frac{1 + a}{2}$ upward to the least grid point $\ge (r_j / 4)\cdot \frac{1 + a}{2}$ (or to $R_{\max}$ if $> R_{\max}$).

For each head stage $s \in \{0, 1, \dots, |P_{\mathrm{head}}|\}$ (before processing prime $q_s$), couple the infinite-depth process $(Y_{\mathrm{sf}, s}, Y_s)$ ($Y_{\mathrm{sf}, 0} = Y_0 = 1$, $R_s := Y_s / Y_{\mathrm{sf}, s} \ge 1$) with the 2D grid-clamped process $(\tilde{Y}_{\mathrm{sf}, s}, \tilde{R}_s)$ ($\tilde{Y}_{\mathrm{sf}, 0} = 1$, $\tilde{R}_0 = 1$) driven by the **same** independent jump $a_s := M_{q_s}^{(\infty)} - 1 \in \mathbb{Z}_{\ge 0}$:
$$\tilde{Y}_{\mathrm{sf}, s+1} \;:=\; \begin{cases} \tilde{Y}_{\mathrm{sf}, s} & (a_s = 0), \\ \min(2 \tilde{Y}_{\mathrm{sf}, s},\ \texttt{YSF\_MAX}) & (a_s \ge 1), \end{cases} \qquad
\tilde{R}_{s+1} \;:=\; \begin{cases} \tilde{R}_s & (a_s \le 1), \\ \mathrm{clamp}_R\!\left(\frac{1 + a_s}{2}\,\tilde{R}_s\right) & (2 \le a_s < a_{\mathrm{lim}}(q_s) \text{ and } \frac{1+a_s}{2}\tilde{R}_s \le R_{\max}), \\ R_{\max} & (a_s \ge a_{\mathrm{lim}}(q_s) \text{ or } \frac{1+a_s}{2}\tilde{R}_s > R_{\max}). \end{cases}$$

### Theorem 3.1 (2D Pathwise Coupling Invariant Across `k`, `FOUR_R`, and `a_lim` Dump)

For every head stage $s \in \{0, 1, \dots, |P_{\mathrm{head}}|\}$, the coupled pair holds **deterministically on every sample path**:
$$\tilde{Y}_{\mathrm{sf}, s} \;=\; \min\bigl(Y_{\mathrm{sf}, s},\ \texttt{YSF\_MAX}\bigr) \qquad \text{and} \qquad \min\bigl(R_s,\ R_{\max}\bigr) \;\le\; \tilde{R}_s \;\le\; R_{\max}.$$
Moreover, $\texttt{YSF\_MAX}$ and $R_{\max}$ are absorbing states of their respective coordinates.

*Proof (Induction on $s$).*
- **Base ($s = 0$):** $\tilde{Y}_{\mathrm{sf}, 0} = 1 = \min(1, \texttt{YSF\_MAX})$ and $\tilde{R}_0 = 1 = \min(1, R_{\max})$.
- **Inductive step ($s \to s + 1$):**
  1. For $Y_{\mathrm{sf}}$: at $a_s = 0$, $Y_{\mathrm{sf}, s+1} = Y_{\mathrm{sf}, s}$ and $\tilde{Y}_{\mathrm{sf}, s+1} = \tilde{Y}_{\mathrm{sf}, s}$. At $a_s \ge 1$ (whether $a_s < a_{\mathrm{lim}}$ or $a_s \ge a_{\mathrm{lim}}$), $Y_{\mathrm{sf}, s+1} = 2 Y_{\mathrm{sf}, s}$, and since $\tilde{Y}_{\mathrm{sf}, s} = \min(Y_{\mathrm{sf}, s}, \texttt{YSF\_MAX})$ and $2\cdot\texttt{YSF\_MAX} > \texttt{YSF\_MAX}$, we get $\tilde{Y}_{\mathrm{sf}, s+1} = \min(2 \tilde{Y}_{\mathrm{sf}, s}, \texttt{YSF\_MAX}) = \min(2 Y_{\mathrm{sf}, s}, \texttt{YSF\_MAX}) = \min(Y_{\mathrm{sf}, s+1}, \texttt{YSF\_MAX})$.
  2. For $R$: note $R_{s+1} = R_s$ for $a_s \le 1$ and $R_{s+1} = \frac{1 + a_s}{2} R_s > R_s$ for $a_s \ge 2$.
     - If $a_s \le 1$: $\tilde{R}_{s+1} = \tilde{R}_s \ge \min(R_s, R_{\max}) = \min(R_{s+1}, R_{\max})$.
     - If $a_s \ge a_{\mathrm{lim}}(q_s)$ (`rem_fr` dump into `NR - 1`): $\tilde{R}_{s+1} = R_{\max} \ge \min(R_{s+1}, R_{\max})$.
     - If $2 \le a_s < a_{\mathrm{lim}}(q_s)$: if $R_s > R_{\max}$, then $\tilde{R}_s = R_{\max}$, so $\frac{1 + a_s}{2}\tilde{R}_s \ge \frac{3}{2} R_{\max} > R_{\max}$ and $\tilde{R}_{s+1} = R_{\max} = \min(R_{s+1}, R_{\max})$; if $R_s \le R_{\max}$, then $\tilde{R}_s \ge R_s$, so $\frac{1 + a_s}{2}\tilde{R}_s \ge \frac{1 + a_s}{2} R_s = R_{s+1}$, and clamping upward in `FOUR_R` (or capping at $R_{\max}$ if $> R_{\max}$) yields $\tilde{R}_{s+1} \ge \min(R_{s+1}, R_{\max})$. $\square$

---

### Lemma 3.2 (Componentwise `prob[k][r_idx]` Dominance and Exact Cubic-Moment Invariants `M3`, `M3_sf`)

At every stage $s \in \{0, \dots, |P_{\mathrm{head}}|\}$ (and for `M3`, `M3_sf` through the entire tail loop up to $2^{24}$):
1. $\forall k \in \{0, \dots, K_{\mathrm{max,sf}} - 1\},\ \forall r_{\mathrm{idx}} \in \{0, \dots, N_R - 1\}$, $\dfrac{\texttt{prob}_s[k][r_{\mathrm{idx}}]}{S} \;\ge\; \mathbb{P}\!\left(\tilde{Y}_{\mathrm{sf}, s} = 2^k \wedge \tilde{R}_s = \frac{\texttt{FOUR\_R}[r_{\mathrm{idx}}]}{4}\right) \;\ge\; 0$.
2. $\dfrac{\texttt{M3}_s}{S} \;\ge\; \mathbb{E}\bigl[Y_s^3\bigr] = \prod_{i < s} \left(1 + \gamma_i \frac{7 q_i^2 - 2 q_i + 1}{(q_i - 1)^3}\right)$ and $\dfrac{\texttt{M3\_sf}_s}{S} \;\ge\; \mathbb{E}\bigl[Y_{\mathrm{sf}, s}^3\bigr] = \prod_{i < s} \left(1 + \frac{7 \gamma_i}{q_i}\right)$.

*Proof.* Identical to [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) Lemma 3.2 using upward `ceil_div` at L206–216 and L226–227 (for `M3_sf`, $1 + \mathbf{1}_{a_i \ge 1}$ equals $2$ with probability $\gamma_i / q_i$ and $1$ with probability $1 - \gamma_i / q_i$, so $\mathbb{E}[(1 + \mathbf{1}_{a_i \ge 1})^3] = (1 - \gamma_i/q_i)\cdot 1 + (\gamma_i/q_i)\cdot 8 = 1 + 7 \gamma_i / q_i$, which at $\gamma_i = 2$ equals $(q_i + 14)/q_i$, matching L207 and L227 verbatim!). $\square$

---

### Theorem 3.3 (Soundness of Stage-$p$ Head Evaluations for $p = 7$ and $11 \le p \le B_{\mathrm{head}}$)

For every endpoint $v \in \{0, \dots, 10\}$ and every head prime $p = q_s \le B_{\mathrm{head}}$, define the Flight 10 net stage-$p$ contribution of cell $u$ (with $Y_{\mathrm{sf}} = Y_{\mathrm{sf}, s}(u)$, $Y = Y_s^{(\mathrm{fin})}(u) \le Y_s^{(\infty)}(u)$, $A = \frac{p - 1}{p}(Y_{\mathrm{sf}} - 1)$, $W = Y - A \ge 1$, $t = (K_p - A)/W$, and $\Phi_{v, u}$ equal to `secant35` if $v \le 8 \wedge \texttt{useSec}\ s\ u$, `branchExp35` if $v \le 8 \wedge \neg\texttt{useSec}\ s\ u$, and `unshrunkHeadExp35` if $v \in \{9, 10\}$):
$$F_{v, p}(u) \;:=\; W\,\Phi_{v, u}(t) \;-\; \bigl(M_{\mathrm{br}, v} - (1 - L_v)\bigr)\,(A - K_p)_+.$$
Then:
1. **At $p = 7$ ($s = 0$, $Y_{\mathrm{sf}} = Y = 1$, $A = 0$, $W = 1$, $t = K_7 \ge 0$):** $\Delta\texttt{head\_J\_base}_7 = 0 = S\cdot\mathrm{fac}_7\,\mathbb{E}[(0 - K_7)_+]$ and $\Delta\texttt{head\_loss\_v}[v]_7 / S \ge \mathrm{fac}_7\,F_{v, 7}$ (L161–175: exact `secant_35_Q(..., K7)` for Case 2, and exact `tab_int` interpolation / AM-GM for Cases 0–1).
2. **At every head prime $11 \le p = q_s \le B_{\mathrm{head}}$:**
   $$\frac{\Delta\texttt{head\_J\_base}_p}{S} \;\ge\; \mathrm{fac}_p\,\mathbb{E}\bigl[(A_s - K_p)_+\bigr], \qquad \frac{\Delta\texttt{head\_loss\_v}[v]_p}{S} \;\ge\; \mathrm{fac}_p\,\mathbb{E}\bigl[F_{v, p}(u)\bigr] \quad (\forall v \in \{0, \dots, 10\}).$$

*Proof of (2).*
Let $E_{\mathrm{in}} := \{Y_{\mathrm{sf}, s} \le \texttt{YSF\_MAX}\} \cap \{R_s \le R_{\max}\}$ and $E_{\mathrm{ov}} := E_{\mathrm{in}}^c = \{Y_{\mathrm{sf}, s} > \texttt{YSF\_MAX}\} \cup \{R_s > R_{\max}\}$. Recall $Y_{\mathrm{sf}, s}(u) = Y_{\mathrm{sf}, s}^{(\infty)}$ and $R_s^{(\mathrm{fin})}(u) \le R_s^{(\infty)}$ (Lemma 2.1). On every grid point $(k, r_{\mathrm{idx}})$, note analytically that `Wn` $= p\,2^k\,\texttt{FOUR\_R}[r_{\mathrm{idx}}] - 4(p - 1)(2^k - 1) \ge 4p\,2^k - 4(p - 1)(2^k - 1) = 4\cdot 2^k + 4p - 4 \ge 4p$ (`CLAIM_V9` L182), so $\tilde{W} = \texttt{Wn} / (4p) \ge 1$.

- **Part A (`head_J_base`):** By Theorem 3.1, on $\{Y_{\mathrm{sf}, s} \le \texttt{YSF\_MAX}\}$ we have $\tilde{Y}_{\mathrm{sf}, s} = Y_{\mathrm{sf}, s}$, so $\tilde{A}_s = A_s$ identically; on $\{Y_{\mathrm{sf}, s} > \texttt{YSF\_MAX}\}$, $(A_s - K_p)_+ \le Y_{\mathrm{sf}, s} \le Y_s \le \frac{Y_s^3}{(\texttt{YSF\_MAX} + 1)^2}$. Combining with Lemma 3.2 (`prob` and `M3`) and upward `ceil_div` reproduces L198 (`jb_num_sum / (p * Kd) + M3 / YSF_P1_SQ`) conservatively!

- **Part B (`head_loss_v[v]` on $E_{\mathrm{in}}$):** On $E_{\mathrm{in}}$, Theorem 3.1 gives $\tilde{Y}_{\mathrm{sf}} = Y_{\mathrm{sf}}$ (so $\tilde{A} = A$!) and $\tilde{R} \ge R^{(\infty)} \ge R^{(\mathrm{fin})}$ (so $\tilde{W} \ge W \ge 1$!).
  - *Subcase $\tilde{A} > K_p$ (L183–185):* Then $A = \tilde{A} > K_p$, so $t = (K_p - A)/W < 0$, $\tilde{t} < 0$, and `useSec = true`. By the exact negative-$t$ affine law (Flight 10 Clause 3d, L892–901), $\Phi_{v, u}(t) = \Phi_{v, u}(0) + M_{\mathrm{br}, v}(-t)$, so $M_{\mathrm{br}, v}(A - K_p)$ cancels identically and leaves
    $$F_{v, p}(u) = W\,\Phi_{v, u}(0) + (1 - L_v)(A - K_p) \;\le\; \tilde{W}\,\texttt{tab\_fr}[v][0] + (1 - L_v)(\tilde{A} - K_p)$$
    (using $W \le \tilde{W}$, $A = \tilde{A}$, $\Phi_{v, u}(0) = \texttt{tab\_fr}[v][0] > 0$, and $1 - L_v > 0$). By Lemma 3.2, this is conservatively bounded by lines L202–203 (`w_pos_sum * tab_int[v][0] / (4*p*S) + (Ld_v - Ln_v) * jb_num_sum / (Ld_v * p * Kd)`).
  - *Subcase $\tilde{A} \le K_p$ (L186–195):* Then $A = \tilde{A} \le K_p$, so $K_p - A = K_p - \tilde{A} \ge 0$, $(A - K_p)_+ = 0$, and $W \le \tilde{W}$ implies $t = \frac{K_p - A}{W} \ge \frac{K_p - \tilde{A}}{\tilde{W}} = \tilde{t} \ge 0$!
    - If $\tilde{t} < K_{\mathrm{sec}}$ (`useSec = true`): by Lemma 2.2(b) (`secant35` nonincreasing) and $W \le \tilde{W}$, $F_{v, p}(u) = W\,\mathrm{secant35}_v(t) \le \tilde{W}\,\mathrm{secant35}_v(\tilde{t}) \le \tilde{W}\,\widehat{\mathrm{tab}}_v(\tilde{t})$ (Lemma 2.2(e)(1)).
    - If $K_{\mathrm{sec}} \le \tilde{t} \le \mathrm{max\_k}$ (`useSec = false`): by Lemma 2.2(a) (`branchExp35 <= E_v^{(\infty)}` nonincreasing) and $W \le \tilde{W}$, $F_{v, p}(u) \le \tilde{W}\,E_v^{(\infty)}(\tilde{t}) \le \tilde{W}\,\widehat{\mathrm{tab}}_v(\tilde{t})$ (Lemma 2.2(e)(2)).
    - If $\tilde{t} > \mathrm{max\_k}$ (`useSec = false`): by Lemma 2.2(e)(3), $F_{v, p}(u) \le \tilde{W}\,\frac{4 e_{3,0}}{27 \tilde{t}^2}$.
    - *(Algebraic identity for `sum_px_lo` & `ex_hi`):* Writing $\tilde{W} = \frac{\texttt{Wn}}{4p}$ and $\tilde{t} = \frac{t_n}{t_d}$ with $t_d = K_d \cdot \texttt{Wn}$:
      $$\frac{\tilde{W}}{t_d} = \frac{\texttt{Wn}/(4p)}{K_d\cdot\texttt{Wn}} = \frac{1}{4 p K_d}, \qquad \tilde{W}\cdot\frac{4 e_{3,0}}{27 \tilde{t}^2} = \frac{\texttt{Wn}}{4p}\cdot\frac{4 e_{3,0}\,t_d^2}{27\,t_n^2} = \frac{e_{3,0}\,\texttt{Wn}\,t_d^2}{27\,p\,t_n^2},$$
      matching L192+L200 and L194+L201 **symbol for symbol**! (Cases 0 & 1 follow identically via Lemma 2.2(e)(4).)

- **Part C (`head_loss_v[v]` on $E_{\mathrm{ov}}$ — why Step 1 Assertion 3 forces `useSec = true` everywhere on $E_{\mathrm{ov}}$!):**
  By Step 1 Assertion 3 (`CLAIM_V9` L51), $\texttt{YSF\_MAX} > B_{\mathrm{head}} \ge p > K_p$ and $R_{\max} = \texttt{FOUR\_R\_MAX} / 4 > B_{\mathrm{head}} \ge p > K_p$.
  - On $\{Y_{\mathrm{sf}} > \texttt{YSF\_MAX}\}$: Theorem 3.1 gives $\tilde{Y}_{\mathrm{sf}} = \texttt{YSF\_MAX} \ge p + 1$, so $\tilde{A} = \frac{p - 1}{p}(\tilde{Y}_{\mathrm{sf}} - 1) \ge \frac{p - 1}{p}\cdot p = p - 1 > K_p$, hence `useSec = true`!
  - On $\{R > R_{\max}\}$: Theorem 3.1 gives $\tilde{R} = R_{\max} > B_{\mathrm{head}} \ge p > K_p$, so $\tilde{W} = \tilde{Y}_{\mathrm{sf}} R_{\max} - \frac{p - 1}{p}(\tilde{Y}_{\mathrm{sf}} - 1) \ge R_{\max} > K_p$, hence either $\tilde{A} > K_p$ or $0 \le \tilde{t} = \frac{K_p - \tilde{A}}{\tilde{W}} \le \frac{K_p}{R_{\max}} < 1 \le K_{\mathrm{sec}}$, so again `useSec = true`!

  Therefore **`useSec = true` holds on every sample path in $E_{\mathrm{ov}}$!** Hence on $E_{\mathrm{ov}}$, using $W \le Y$, $A \le Y_{\mathrm{sf}} \le Y$, $1 - L_v \le 1$, and nonincreasing monotonicity of `secant35` (for Case 2) / `unshrunkHeadExp35` (for Cases 0–1):
  - if $A \le K_p$: $F_{v, p}(u) = W\,\Phi_{v, u}(t) \le W\,\Phi_{v, u}(0) \le Y\,\texttt{tab\_fr}[v][0]$;
  - if $A > K_p$: $F_{v, p}(u) = W\,\Phi_{v, u}(0) + (1 - L_v)(A - K_p) \le Y\,\texttt{tab\_fr}[v][0] + Y = (1 + \texttt{tab\_fr}[v][0])\,Y$.
  In both cases, $F_{v, p}(u) \le (1 + \texttt{tab\_fr}[v][0])\,Y$ on $E_{\mathrm{ov}}$. Finally:
  - on $\{Y_{\mathrm{sf}} > \texttt{YSF\_MAX}\}$, $Y \ge Y_{\mathrm{sf}} \ge \texttt{YSF\_MAX} + 1 \implies Y \le \frac{Y^3}{(\texttt{YSF\_MAX} + 1)^2}$;
  - on $\{R > R_{\max}\}$, $Y = Y_{\mathrm{sf}} R \ge R > R_{\max} \implies Y < \frac{Y^3}{R_{\max}^2} = \frac{16 Y^3}{\texttt{FOUR\_R\_MAX}^2}$.
  Union-bounding $\mathbf{1}_{E_{\mathrm{ov}}} \le \mathbf{1}_{Y_{\mathrm{sf}} > \texttt{YSF\_MAX}} + \mathbf{1}_{R > R_{\max}}$, taking expectations, and applying Lemma 3.2 (`M3 >= S * E[Y^3]`) + upward `ceil_div` reproduces L196 (`ov_M3_int`) and L204 (`(S + tab_int[v][0]) * ov_M3_int / S`) **symbol for symbol**! $\square$

---

## 4. Zero-Subtraction Pure-Positive Tail (`p > B_head`), RS1962/Binomial Terminal Tail (`p > 2^24`), and Complete Directed-Rounding Audit

### Theorem 4.1 (Zero-Subtraction Pure-Positive Tail & Terminal Sums, `CLAIM_V9` L219–238)

For every tail prime $p = q_s > B_{\mathrm{head}}$ ($\gamma_p = 2$, $K_p = \frac{p - 1}{2}$, $\mathrm{fac}_p = \frac{2}{p - 1}$, `useSec = false`):

1. **Tail `J_base` (`tail_J_base` L225, `term_J_base` L236):** Since $A_s = \frac{p - 1}{p}(Y_{\mathrm{sf}, s} - 1) \le Y_{\mathrm{sf}, s}$, AM-GM gives
   $$\mathrm{fac}_p\,\mathbb{E}\bigl[(A_s - K_p)_+\bigr] \;\le\; \frac{2}{p - 1}\cdot\frac{4}{27 ((p - 1)/2)^2}\,\mathbb{E}\bigl[Y_{\mathrm{sf}, s}^3\bigr] \;=\; \frac{32\,\mathbb{E}[Y_{\mathrm{sf}, s}^3]}{27 (p - 1)^3}.$$
   For $B_{\mathrm{head}} < p \le 2^{24}$, Lemma 3.2 gives `tail_J_base` (L225). For $p > 2^{24}$, since $Y_{\mathrm{sf}, s} \le Y_s$ pathwise, $\mathbb{E}[Y_{\mathrm{sf}, s}^3] \le \mathbb{E}[Y_s^3]$ (and Step 5 L230 explicitly asserts `M3_sf <= M3`); summing via the exact RS1962 Theorem 2 `(3.3)–(3.4)` + Erdős binomial $\binom{2n}{n} < 4^n$ dyadic bound of [LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) §§5.3–5.4 ($\sum_{p > 2^{24}} \frac{\mathbb{E}[Y_p^3]}{(p-1)^3} < \frac{37 \cdot 2 \cdot 40}{10 \cdot 24 \cdot 3}\frac{M_3(2^{24})}{N_{\mathrm{cut}}^2}$, justified by Step 1 Assertions 1, 4, 5) gives `term_J_base` (L236).

2. **Tail endpoint loss (`tail_sf`, `tail_nsf`, `tail_hi_c`, `tail_hi_m3` L221–224; `term_*` L231–235):**
   For every endpoint $v \in \{0, \dots, 10\}$, let $X_v$ denote the infinite-depth head variable (mass $M_{\mathrm{br}, v} \in [1 - L_v, 1]$, $\mathbb{E}[X_v^3] \le e_{3, 0}$, independent of $(Y_{\mathrm{sf}, s}, Y_s)$). Because $M_{\mathrm{br}, v} - (1 - L_v) \ge 0$ on **all 11 endpoints**, dropping the nonpositive subtraction term gives
   $$\mathbb{E}\bigl[F_{v, p}(u)\bigr] \;\le\; \mathbb{E}\!\left[W_s\,E_v^{(\infty)}\!\left(\frac{K_p - A_s}{W_s}\right)\right] \;=\; \mathbb{E}\!\left[\bigl(W_s X_v + A_s - K_p\bigr)_+\right].$$
   Substitute $W_s = 1 + \frac{p - 1}{p}(Y_s - Y_{\mathrm{sf}, s}) + \frac{1}{p}(Y_s - 1)$ and $A_s = \frac{p - 1}{p}(Y_{\mathrm{sf}, s} - 1)$ (using $Y_s^{(\mathrm{fin})} \le Y_s$ and $Y_s - Y_{\mathrm{sf}, s} \ge 0$), split $K_p = \alpha_1 K_p + \alpha_2 K_p + \alpha_3 K_p$ ($\alpha_i = a_{i,p}/100 > 0$, $\alpha_1 + \alpha_2 + \alpha_3 = 1$, Step 1 Assertion 2 L50), and apply subadditivity of $(\cdot)_+$ plus AM-GM $(Z - \alpha_i K_p)_+ \le \frac{16 Z^3}{27 \alpha_i^2 (p - 1)^2}$:
   $$\begin{aligned}
   \mathrm{fac}_p\,\mathbb{E}\!\left[(W_s X_v + A_s - K_p)_+\right]
   &\;\le\; \mathrm{fac}_p\,\mathbb{E}\bigl[(Y_{\mathrm{sf}, s} - \alpha_1 K_p)_+\bigr]
     + \mathrm{fac}_p\,\mathbb{E}\bigl[(Y_s X_v - \alpha_2 K_p)_+\bigr]
     + \mathrm{fac}_p\,\mathbb{E}\!\left[\bigl((1 + Y_s / p) X_v - \alpha_3 K_p\bigr)_+\right] \\
   &\;\le\; \frac{32\,\mathbb{E}[Y_{\mathrm{sf}, s}^3]}{27 \alpha_1^2 (p - 1)^3}
     + \frac{32\,e_{3, 0}\,\mathbb{E}[Y_s^3]}{27 \alpha_2^2 (p - 1)^3}
     + \frac{128\,e_{3, 0}}{27 \alpha_3^2 (p - 1)^3}
     + \frac{128\,e_{3, 0}\,\mathbb{E}[Y_s^3]}{27 \alpha_3^2\,p^3\,(p - 1)^3},
   \end{aligned}$$
   where the third term uses elementary convexity $(1 + Y_s / p)^3 \le 4(1 + Y_s^3 / p^3)$ and independence $\mathbb{E}[(1 + Y_s^3 / p^3) X_v^3] \le e_{3, 0}(1 + \mathbb{E}[Y_s^3]/p^3)$.
   - For $B_{\mathrm{head}} < p \le 2^{24}$, Lemma 3.2 and upward `ceil_div` reproduce `tail_sf`, `tail_nsf`, `tail_hi_c`, `tail_hi_m3` (L221–224) **symbol for symbol**!
   - For $p > 2^{24} = N_{\mathrm{cut}}$: applying the RS1962/binomial dyadic sum to `term_sf` (using $\mathbb{E}[Y_{\mathrm{sf}}^3] \le \mathbb{E}[Y^3]$ and `M3_sf <= M3` at L230), `term_nsf`, and `term_hi_m3` (using $p^3 > N_{\mathrm{cut}}^3 \implies N_{\mathrm{cut}}^2 \cdot N_{\mathrm{cut}}^3 = N_{\mathrm{cut}}^5$), and applying exact elementary telescoping $\sum_{p > N_{\mathrm{cut}}} \frac{1}{(p - 1)^3} < \frac{1}{2(N_{\mathrm{cut}} - 1) N_{\mathrm{cut}}}$ ([LINK2_DP_AND_TAIL_PROOF.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/LINK2_BRIDGE/LINK2_DP_AND_TAIL_PROOF.md) §5.5) to `term_hi_c` ($\frac{128}{27}\cdot\frac{1}{2} = \frac{64}{27} = \frac{16}{27}\cdot 4$) reproduces L231–235 **symbol for symbol**! $\square$

---

### Table 4.1: Complete Line-by-Line Directed-Rounding Audit (`CLAIM_V9_SQUAREFREE_BLIND.txt`, `a64208c3...`)

| `CLAIM_V9` Lines | Operation / Quantity | True Target | Direction Required | Audit Status |
|---|---|---|---|---|
| L36 | `ceil_div(n, d) = -((-n) // d)` ($d > 0$) | $\lceil n/d \rceil$ | $\ge n/d$ | Exact integer ceiling |
| L38–45 | `FOUR_R` (`4..40`, `ceil_div(*105, 100)`) & `R_MULT` | $N_R = 255$, $R_{\max} = 2{,}054{,}165 / 4$, `req = ceil_div(FOUR_R[j]*(1+a), 2)` | Upward clamping $\tilde{R} \ge \min(R, R_{\max})$ | Proved in Theorem 3.1 |
| L48–54 | Step 1 Assertions 1–6 | $N_{\mathrm{cut}} = 2^{24}$, $\sum \alpha_i = 1$, $0 < K_{\mathrm{sec}} < \mathrm{max\_k}$, `YSF_MAX > B_head`, `FOUR_R_MAX > 4*B_head`, $A_M \ge 3, B_{5,M} \ge 1$, $A_{\mathrm{max,ext}} \ge 10$, RS1962 assertions | Exact integer checks | All 6/6 self-contained inside `CLAIM_V9` (§5) |
| L58–74 | Helper 2A: `exact_exc_unshrunk_35` | Exact `e3_0 == 3317/48`, `exc_c1`, `exc_c0`, `e3_c1, e3_c0 <= e3_0` | Zero dropped mass $m \le 400$; `e3_0_int` upward | Proved in Lemma 2.2(a),(c) |
| L76–101 | Helper 2B: `exact_exc_box35_unsplit` | Exact infinite-depth `exc_box[0..401]`, `M_br`, `E1_br`, `E3_br` | `M_br >= 1 - L_v`, `E3_br <= e3_0`, zero dropped mass $m \le 400$ | Proved in Lemma 2.2(a),(c) |
| L103–126 | Helper 2C: `secant_35_Q` | Flight 10 `secant35` (L664–712) | Exact `Fraction` | Bit-for-bit identical (`135/135` checked, Lemma 2.2(c)–(d)) |
| L129–150 | Step 3: all `11` endpoints, `use_secant_p7[v]`, patched `tab_fr[v][K_sec] = max(sec[K_sec], exc_box[K_sec])`, unified monotonicity & `tab_int[v][k] = ceil_div(...)` | Uniform `useSec` majorization on `[0, 12)` & `[12, 400]` across all `11` endpoints | `tab_fr[v][k] >= tab_fr[v][k+1] >= 0`; `tab_int` upward on ALL `v in 0..10` | Proved in Lemma 2.2(e); `11/11` checked (§5) |
| L153–154 | Schedule parse | `P_head[0] == 7`, `0 < gd < gn < p*gd`, `sorted(sched) == P_head` | Strict rational domain | `17,981/17,981` rows confirmed (§5) |
| L161–176 | Stage `p = 7` | $S\cdot\mathrm{fac}_7\,F_{v, 7}$ (`secant35(K7)` for Case 2, `tab_int` / AM-GM for Cases 0–1) | $\ge$, double `ceil_div` upward | Proved in Theorem 3.3(1) |
| L178–204 | Head DP (`11 <= p <= B_head`): `sum_px_lo`, `sum_px_hi`, `w_pos_sum`, `jb_num_sum`, `ov_M3_int`, `head_J_base`, `head_loss_v` | $S\cdot\mathrm{fac}_p\,\mathbb{E}[(A_s - K_p)_+]$, $S\cdot\mathrm{fac}_p\,\mathbb{E}[F_{v, p}(u)]$ | $\ge$, `Wn >= 4*p`, `Ld_v - Ln_v > 0`, `useSec = true` on $E_{\mathrm{ov}}$, all terms $\ge 0$, `ceil_div` upward | Proved in Theorem 3.3(2) |
| L205–217 | `M3`, `M3_sf`, & 2D `prob` transition (`a_lim` dump to `NR - 1`) | Componentwise `prob` dominance + exact `M3`, `M3_sf` | $\ge$, `p0_fr > 0`, `ceil_div` upward | Proved in Theorem 3.1 & Lemma 3.2 |
| L219–227 | Zero-sub tail loop (`B_head < p <= 2^24`) | `tail_sf`, `tail_nsf`, `tail_hi_c`, `tail_hi_m3`, `tail_J_base`, `M3`, `M3_sf` | $\ge$, `M_br >= 1 - L_v`, `ceil_div` upward | Proved in Theorem 4.1 |
| L229–240 | Terminal tail (`p > 2^24`), `assert M3_sf <= M3` (L230), & `OBJ_v` | RS1962 Thm 2 `(3.3)–(3.4)` + Erdős binomial + telescoping `64/27` | $\ge$, `M3_sf <= M3`, `ceil_div` upward | Proved in Theorem 4.1 |

---

## 5. Assembly of Proof of Theorem XV and Zero-Aux-Dependency Precondition Receipt

### Proof Assembly of Theorem XV (from Flight 10 Clause 4c + $(\star_{\mathrm{V9}})$)

Assume Flight 10 `SquarefreeAllStageSecantProp` and $(\star_{\mathrm{V9}})$ (`OBJ_int < 10^30 ∧ J_base_int < 10^30`). Given any $S : \mathrm{Finset}\ \mathrm{Row}$ with `CoversAllInt S ∧ DistinctOddModuliGtOne S`, instantiate Lemma 2.1 to obtain `(H, qAt, eAt, m, A, B, δ, G, useSec)` with `A_M = 18`, `B5_M = 12`.
1. Combining Theorems 3.3 and 4.1:
   $$J_{\mathrm{base,stage}} \;=\; \sum_{j = 0}^{m - 1} \mathrm{fac}_{q_j}\,\mathbb{E}\bigl[(A_j - K_{q_j})_+\bigr] \;\le\; \frac{\texttt{head\_J\_base} + \texttt{tail\_J\_base} + \texttt{term\_J\_base}}{10^{30}} \;=\; \frac{\texttt{J\_base\_int}}{10^{30}} \;<\; 1.$$
2. For every one of the 11 endpoints $v \in \{0, \dots, 10\}$ (identifying `sVert3` with `verts_s_3` by Lemma 2.2(d)), combining Lemma 2.2, Theorem 3.3, and Theorem 4.1 yields:
   $$F_v^{\mathrm{F10}}(S) \;\le\; \frac{\texttt{ceil\_div}(S\cdot L_{n, v}, L_{d, v}) + \texttt{head\_loss\_v}[v] + \texttt{tail\_tot}}{10^{30}} \;=\; \frac{\texttt{OBJ\_v}}{10^{30}} \;\le\; \frac{\texttt{OBJ\_int}}{10^{30}} \;<\; 1.$$
   Hence `All11EndpointsLe A B 18 12 c_stage t_stage useSec_stage J_base_stage (OBJ_int / 10^30)` holds with `pyDPBound := OBJ_int / 10^30 < 1`!
3. Applying **Flight 10 Clause 4c (`Target.lean` L928–951)** immediately yields BOTH `HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S` AND `HasRepeatedSquarefreeMixed35FreeCofactor S`! $\square$

---

### Zero-Aux-Dependency Accounting & Independent Precondition Corroboration (Zero DP / Zero Leak)

> **Zero external finite-computation dependency beyond `CLAIM_V9_SQUAREFREE_BLIND.txt`:** Every single numerical assertion invoked in the proof above — Step 1 Assertions 1–6 (L49–54, including `YSF_MAX > B_head`, `FOUR_R_MAX > 4*B_head`, `0 < K_sec < max_k`, `A_M >= 3`, `B5_M >= 1`, `A_max_ext >= 10`, RS1962 bounds), `e3_0 == 3317/48`, `e3_c1, e3_c0, E3_br <= e3_0`, `0 <= L_v < 1`, `M_br >= 1 - L_v`, unified `tab_fr[v][k] >= tab_fr[v][k+1] >= 0` & upward `tab_int[v][k]` on all 11 endpoints (L148–150), `Wn >= 4*p`, `p0_fr > 0`, `K7 >= 0`, `0 < gd < gn < p*gd` with exact `P_head` key equality, and `M3_sf <= M3` (L230) — is **asserted directly inside `CLAIM_V9_SQUAREFREE_BLIND.txt` (`a64208c3...`)**!

The standalone zero-float script [verify_link2_thm15_preconditions_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/verify_link2_thm15_preconditions_exact.py) (exit code `0`, strictly zero DP execution and zero `OBJ_int`/`J_base_int` computation) independently corroborates every analytical alignment check:
- `17,981 / 17,981` rows of `schedules_v9.json` pass `0 < gd < gn < p * gd` and exact `P_head` key equality (`7..199,999`, $\gamma_7 = 151/100$, $K_7 = 306/151$, $\gamma_p \in [1.12, 1.71]$).
- Grid & overflow dominance: `NR = 255`, `FOUR_R_MAX = 2,054,165 > 800,000 = 4 * B_head` ($R_{\max} = 513{,}541.25 > 200{,}000$), `YSF_MAX = 8,388,608 > 200,000 = B_head`.
- Flight 10 `secant35` vs. `CLAIM_V9` `secant_35_Q` (including `sVert3` ↔ `verts_s_3` permutation): **`135 / 135` exact rational matches** across all 9 Case-2 endpoints and all $t \in \{0, \dots, 13, K_7\}$.
- Patched `[11, 12)` & `[12, 13)` boundary monotonicity (`tab_fr[12] = max(sec[12], exc_box[12])`): **`9 / 9` PASS** (`tab[11] >= 1.88e-2 >> tab[12] <= 1.34e-2 >> tab[13]`, bump at $k = 12$ is $\le 1.415 \times 10^{-7}$ on `:R` corners and `0` on `:B`/`:0` corners; `tab_fr[k] >= tab_fr[k+1] >= 0` across all `k = 0..400` and all 11 endpoints).

---

### Referee Checklist (for `@critic` and Strict-Blind Second-Family Step-by-Step Proof Review)

1. **Zero-leak & parametric isolation:** Verify this document computes/cites zero V9 `OBJ_int`/`J_base_int` values and states Theorem XV purely parametrically in Flight 10 + $(\star_{\mathrm{V9}})$.
2. **Lemma 2.1 & 2.2 (Flight 10 alignment & uniform `useSec`):** Verify refined `UnitGrid`s covering `a_lim(q)`, `m = 0` & `k >= m` boundary cases, `secant35` monotonicity on $\mathbb{R}$, and patched `tab_fr[K_sec] = max(sec[K_sec], exc_box[K_sec])` making uniform `useSec(j, u) := (\tilde{A} > K_q \vee \tilde{t} < K_{\mathrm{sec}})` conservative on both $[11, 12)$ and $[12, 13)$.
3. **Theorems 3.1–3.3 (2D `(Y_sf, 4*R)` DP & overflow):** Verify exact pathwise invariant $\tilde{Y}_{\mathrm{sf}} = \min(Y_{\mathrm{sf}}, \texttt{YSF\_MAX})$ and $\min(R, R_{\max}) \le \tilde{R} \le R_{\max}$, exact `Wn` cancellation in `sum_px_lo` and `4`-cancellation in `ex_hi`, `Wn >= 4*p`, and Step 1 Assertion 3 (`YSF_MAX > B_head`, `FOUR_R_MAX > 4*B_head`) guaranteeing `useSec = true` across all of $E_{\mathrm{ov}}$.
4. **Theorem 4.1 & Table 4.1 (Zero-sub tail & directed rounding):** Verify nonpositivity of dropped subtraction term $-(M_{\mathrm{br}} - (1 - L_v))(A - K_p)_+ \le 0$, 3-way split $\alpha_1 + \alpha_2 + \alpha_3 = 1$, $(1 + Y/p)^3 \le 4(1 + Y^3/p^3)$ yielding `128`, `N_cut^5` in `term_hi_m3`, telescoping `64/27 = (16/27)*4` in `term_hi_c`, and zero non-conservative rounding directions across L36–239.
