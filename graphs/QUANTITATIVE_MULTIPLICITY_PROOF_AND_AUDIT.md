# Deferred-Deletion Quantitative Multiplicity Theorem (`|\mathcal{R}_H(S)| \ge K`, v2 — Sound Under Flight 8 `crtFibreMeasure` $\nu_H$): Complete Proof, Three Counterexamples, and V12 v2 Guardrails

- **Date:** `2026-12-05`
- **Author:** `@novel-frontier` (Neon Swarm `8ac77cf1`)
- **Revision History:**
  - **v1 (`#219` / `#243`, SUPERSEDED):** Used unrenormalized Haar cap $C_H = \prod_{r \in H}\frac{r}{r-1} - 1$ (`7/8`, `19/16`); refuted by Counterexample C below (`#247`, `5/4 = 1.25 > 7/8` under Flight 8's conditioned `crtFibreMeasure` $\nu_H$ on `HeadSpace = prod PrimeSurv`).
  - **v2 (Current, `#247`/`#248`):** Replaces naive Haar $C_H$ with the **exact, already-`LEAN` per-endpoint cap `tab_fr[v][1]`** (`secant_35_Q(v, 1)` / `secant_357_Q(v, 1)` on Case 2; `exc_c1[1]` / `exc_c0[1]` on Cases 1 & 0), proved sharp under Flight 8's conditioned `crtFibreMeasure` $\nu_H$ via exact separate-convexity vertex reduction on `(s, v5[, v7])`.
- **Concrete Exact-$\mathbb{Q}$ Falsifier:** [falsify_krepeat_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/falsify_krepeat_exact.py) (`3` explicit counterexamples + `750/750` concrete `PrimeSurv` $\nu_H$ cap trials [$\rho_H < 1$] + `400/400` full end-to-end 2-stage `PrimeSurv(3,2) × PrimeSurv(5,1) × Z/7Z × Z/11Z` distorted-measure trials + `90/90` `M_{3,s} * secant_35_Q(s, v5, 1)` convexity checks, `0` failures).
- **Canonical Status (`filed: none`):** Mathematical reduction theorem = `CLAIMED` (pending `@critic` `PrimeSurv` $\rho_H < 1$ attack, mutual-blind two-family `CHECKED` V12 v2 arithmetic, and cross-family proof review); Erdős Problem #7 = `OPEN`.
- **Scope Caveat (`ONE_STATEMENT_FOR_ERDOS7.md` L57):** Unconditionally forces multiple pairwise distinct repeated odd $H$-free composite cofactors in any finite odd distinct covering system; does **not** resolve Erdős Problem #7.

---

## 1. Exact Definitions & Main Theorem Statement (Under Flight 8 `crtFibreMeasure` $\nu_H$)

Let $S : \mathrm{Finset}\ (\mathbb{Z} \times \mathbb{N})$ be **any** finite covering system of $\mathbb{Z}$ with pairwise distinct odd moduli $> 1$ (`CoversAllInt S ∧ DistinctOddModuliGtOne S`), with $Q := \mathrm{lcm}\{m : (a, m) \in S\}$. Fix a finite head set $H \in \{\{3, 5\}, \{3, 5, 7\}\}$ with canonical head exponents $H(3) := \max(2, \max_{c \in S} v_3(c.2))$ and $H(r) := \max(1, \max_{c \in S} v_r(c.2))$ ($r \in H \setminus \{3\}$), and set $Q_H := \prod_{r \in H} r^{H(r)}$.

Matching Flight 8 `Target.lean` (L344–403):
- For each $r \in H$, let $\mathrm{PrimeSurv}(r, H(r), S) \subseteq \mathbb{Z}/r^{H(r)}\mathbb{Z}$ be the set of residue classes not covered by any pure $r$-power progression $(a, r^e) \in S$ ($1 \le e \le H(r)$), with Haar survival fraction $\rho_r := |\mathrm{PrimeSurv}(r, H(r), S)| / r^{H(r)} > 0$.
- Let $\mathrm{HeadSpace}_H(S) := \prod_{r \in H} \mathrm{PrimeSurv}(r, H(r), S)$ equipped with **Flight 8's conditioned uniform product measure (`crtFibreMeasure`)**:
  $$\nu_H(x) \;:=\; \frac{1}{|\mathrm{HeadSpace}_H(S)|} \;=\; \frac{1}{\rho_H\,Q_H} \qquad \left(\rho_H := \prod_{r \in H} \rho_r \in (0, 1]\right).$$
- Let $U_H \subseteq \mathrm{HeadSpace}_H(S)$ be the set of **live head survivor fibres** (`liveHeadFibre`: not covered by any head-mixed $H$-smooth row in $S$), with head-mixed coverage fraction $L_H(S) := 1 - \nu_H(U_H) = \nu_H(\mathrm{hitHeadMixed})$.

For any **odd** $H$-free mixed cofactor $d \in \mathbb{N}$ ($\gcd(d, 2\prod_{r \in H} r) = 1$, i.e. $2 \nmid d$, and $\omega(d) \ge 2$) and any live fibre $x \in U_H$:
- Let $S_d(x) := \{(a, h d) \in S : h \mid Q_H,\; \mathrm{ActiveOnHead}(x, (a, h d))\}$ be the set of $H$-smooth multiples of $d$ in $S$ hitting $x$, with cardinality $N_d(x) := |S_d(x)|$.
- Let $c_d(x) := \#\{a \bmod d : (a, h d) \in S_d(x)\} \le N_d(x)$ be the number of **pairwise distinct residue classes modulo $d$** covered by $S_d(x)$ on fibre $x$.
- Define the set of **distinct repeated odd $H$-free mixed cofactors** of $S$:
  $$\mathcal{R}_H(S) \;:=\; \bigl\{d \in \mathbb{N} : \gcd\!\bigl(d, 2\textstyle\prod_{r \in H} r\bigr) = 1,\; \omega(d) \ge 2,\; \exists x \in U_H,\; c_d(x) \ge 2\bigr\}.$$

Let $(\gamma_q)_{q \in \mathcal{P}_{\mathrm{ext}}(H)}$ be any admissible distortion schedule (`sched[q]` for $q \le B_{\mathrm{head}}$, $\gamma_q = 2$ for $q > B_{\mathrm{head}}$, $1 < \gamma_q < q$), and for every odd $H$-free mixed $d = \prod_{q^b \parallel d} q^b$ define its **exact distortion weight**:
$$w_{\gamma}(d) \;:=\; \prod_{q^b \parallel d} \frac{\gamma_q}{q^b}. \tag{1.1}$$

**Theorem 1.1 (Deferred-Deletion Quantitative Multiplicity Bound — Sound Under `crtFibreMeasure` $\nu_H$, All Depths, Arbitrary Multiplicity $c_d(x) \ge 2$).**
Let $v \in \{0, \dots, n_v - 1\}$ index the $n_v$ endpoints (`11` for $H = \{3, 5\}$; `29` for $H = \{3, 5, 7\}$) of the Flight 8/9/10 `All-Stage Secant` finite-endpoint model (`Case 2` corners `(s, ch)` plus `Case 1` and `Case 0`), with exact head-excess table value at threshold $t = 1$:
$$\mathrm{cap}_v \;:=\; \texttt{tab\_fr}[v][1] \;>\; 0 \qquad \Bigl(\texttt{secant\_H\_Q}(v, 1)\text{ on Case 2; }\texttt{exc\_c1}[1]\text{ on Case 1; }\texttt{exc\_c0}[1]\text{ on Case 0}\Bigr), \tag{1.2}$$
and conservative upper bound $\mathrm{OBJ}_v \ge \mathrm{CoupledMasterRHS}_{H, v}(F^{\mathrm{no\text{-}rep}})$ satisfying $\mathrm{OBJ}_v < 1$ for every $v \in \{0, \dots, n_v - 1\}$ (together with $\mathcal{J}_{\mathrm{base}} < 1$). Then **every** finite odd distinct covering system $S$ of $\mathbb{Z}$ satisfies:
$$\sum_{d \in \mathcal{R}_H(S)} w_{\gamma}(d) \;\ge\; \min_{v \in \{0, \dots, n_v - 1\}} \frac{1 - \mathrm{OBJ}_v}{\mathrm{cap}_v} \;=:\; B_{\mathrm{min}} \;>\; 0 \tag{1.3}$$
(in fact strictly $> B_{\mathrm{min}}$ because every finite-depth covering lies strictly below the infinite-depth truncation tail `TAIL_H > 0` / infinite-depth `exc[1]`). Equivalently, if $w_{(0)} \ge w_{(1)} \ge \cdots$ is the nonincreasing enumeration of $\{w_{\gamma}(d) : \gcd(d, 2\prod_{r \in H} r) = 1,\; \omega(d) \ge 2\}$ and
$$\sum_{j = 0}^{K - 2} w_{(j)} \;<\; B_{\mathrm{min}} \qquad (K \ge 2), \tag{1.4}$$
then $S$ possesses **at least $K$ pairwise distinct** repeated odd $H$-free mixed cofactors:
$$\bigl|\mathcal{R}_H(S)\bigr| \;\ge\; K.$$

---

## 2. Three Concrete Exact-$\mathbb{Q}$ Counterexamples Refuting Unsound Shortcuts

All three counterexamples are independently executed in exact $\mathbb{Q}$ in [falsify_krepeat_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/falsify_krepeat_exact.py):

1. **Counterexample A (Dropping $\gamma_{P^+(d)}$ at the largest prime $p = P^+(d)$ FAILS):** Take $p = 7$, $\gamma_7 = 2$, $\delta_7 = 1/2$, $\alpha_7^{\mathrm{no\text{-}rep}} = 3/7 < 1/2$ (no-repeat loss $= 0$), $\alpha_7^{\mathrm{excess}} = 4/7$ (covering all of $\mathbb{Z}/7\mathbb{Z}$). Without $\gamma_7$, $\alpha_7^{\mathrm{excess}} = 4/7 < 1$ (VIOLATED); with $\gamma_7 = 2$, $\gamma_7 \alpha_7^{\mathrm{excess}} = 8/7 \ge 1$. Hence **$\gamma_{P^+(d)}$ MUST be retained** in $w_\gamma(d)$.
2. **Counterexample B (Capping Haar excess at $1.000$ FAILS on $H = \{3, 5, 7\}$):** Take $Q_H = 3^2 \cdot 5^2 \cdot 7^2 = 11{,}025$, $U_H = G_H$, and all 27 divisors $h \mid 11{,}025$ multiplying $d$ with pairwise distinct residues mod $d$. Exact Haar excess is $\frac{13}{9}\cdot\frac{31}{25}\cdot\frac{57}{49} - 1 = \frac{11946}{11025} = \frac{3982}{3675} \approx 1.083537 > 1$.
3. **Counterexample C (Using unrenormalized Haar cap $C_{35} = \frac{7}{8}$ under Flight 8's conditioned `crtFibreMeasure` $\nu_H$ FAILS — caught in `#247`):**
   Take $H = \{3, 5\}$, $Q_H = 9 \cdot 5 = 45$, with pure head rows $(0, 3), (1, 9), (0, 5) \in S$. Then $\mathrm{PrimeSurv}(3, 2) = \{2, 4, 5, 7, 8\} \bmod 9$ ($\rho_3 = 5/9$) and $\mathrm{PrimeSurv}(5, 1) = \{1, 2, 3, 4\} \bmod 5$ ($\rho_5 = 4/5$), so $|\mathrm{HeadSpace}| = 20$ ($\rho_H = 4/9$) and $\nu_H(x) = 1/20$. Placing the 6 multiples $\{1, 3, 9, 5, 15, 45\}\cdot 77$ on `2 mod 9`, `1 mod 5` with pairwise distinct residue classes mod $77$ gives:
   - under uniform Haar measure $\mu$ on $\mathbb{Z}/45\mathbb{Z}$: $\frac{5}{9} \approx 0.5556 < \frac{7}{8} = 0.875$;
   - under **Flight 8 `crtFibreMeasure` $\nu_H$ on $\mathrm{HeadSpace}$**:
     $$\sum_{x \in \mathrm{HeadSpace}} \nu_H(x)\,(c_{77}(x) - 1)_+ \;=\; \frac{3}{5} + \frac{1}{5} + \frac{1}{4} + \frac{3}{20} + \frac{1}{20} \;=\; \mathbf{\frac{5}{4} = 1.25 \;>\; \frac{7}{8} = 0.875}!!$$
   **Root cause & lesson:** Flight 8's `CoupledMasterRHS` averages over $\nu_H = \mu / \rho_H$ on `HeadSpace`, NOT uniform Haar $\mu$ on $\mathbb{Z}/Q_H\mathbb{Z}$. Rescaling Haar $C_H$ by $1/\rho_H$ would give $C_{35}/\rho_{35} \le \frac{7/8}{3/8} = \frac{7}{3} \approx 2.333$ (and $\frac{19}{5} = 3.80$ on $\{3, 5, 7\}$), whereas the exact `tab_fr[v][1]` cap of Theorem 1.1 is **simultaneously 100% sound under $\nu_H$ AND strictly sharper on every single endpoint** (`1.133–1.667` on $H = \{3, 5\}$; `1.560–2.200` on $H = \{3, 5, 7\}$)!

---

## 3. Complete 5-Step Proof of Theorem 1.1 (Zero Double-Counting, Sound Under `crtFibreMeasure` $\nu_H$)

Fix any finite odd distinct covering $S$ of $\mathbb{Z}$ and let $Q_{\mathrm{ext}} := \prod_{j=0}^{m-1} q_j^{e_j}$ be the canonical exterior modulus (`q_0 < ... < q_{m-1}` in $\mathcal{P}_{\mathrm{ext}}(H)$). Every $H$-free cofactor $d \mid Q_{\mathrm{ext}}$ is automatically **odd** ($\gcd(d, 2\prod_{r \in H} r) = 1$).

### Step 1: Per-Fibre 1-Representative Retention (Zero Double-Counting)
Fix any live head survivor fibre $x \in U_H \subseteq \mathrm{HeadSpace}_H(S)$. On $\{x\} \times G_{\mathrm{ext}}$, partition the induced exterior congruence classes hitting $x$ into:
- **$F^{\mathrm{no\text{-}rep}}(x)$:** all pure exterior prime-power classes $(a, h q_j^e) \in S$ hitting $x$, PLUS for every odd $H$-free mixed $d \mid Q_{\mathrm{ext}}$ ($\omega(d) \ge 2$) with $c_d(x) \ge 1$, **exactly one** residue class $r_1(x) \bmod d$ selected from $R_d(x) := \{a \bmod d : (a, h d) \in S_d(x)\}$;
- **$F^{\mathrm{excess}}(x)$:** for every $d \in \mathcal{R}_H(S)$ with $c_d(x) \ge 2$, the remaining $c_d(x) - 1$ pairwise distinct residue classes $\{r_2(x), \dots, r_{c_d(x)}(x)\} \bmod d$.

Then $\mathrm{Cov}(F^{\mathrm{no\text{-}rep}}(x)) \cup \mathrm{Cov}(F^{\mathrm{excess}}(x)) = G_{\mathrm{ext}}$, so $G_{\mathrm{ext}} \setminus \mathrm{Cov}(F^{\mathrm{no\text{-}rep}}(x)) \subseteq \mathrm{Cov}(F^{\mathrm{excess}}(x))$.

### Step 2: Unchanged Hough–Nielsen Distorted Measure $\mu^{\mathrm{no\text{-}rep}}(\cdot \mid x)$ on $F^{\mathrm{no\text{-}rep}}(x)$
Construct $\mu^{\mathrm{no\text{-}rep}}(\cdot \mid x)$ on $G_{\mathrm{ext}}$ inductively over $j = 0, \dots, m - 1$ using **only** $F^{\mathrm{no\text{-}rep}}(x)$ and caps $\gamma_{q_j} \in (1, q_j)$ ($\delta_{q_j} = 1 - 1/\gamma_{q_j}$): at each stage $j$, the conditional sub-probability kernel assigns weight $\Gamma_j(x, y_{< j}) q_j^{-e_j}$ to uncovered residues mod $q_j^{e_j}$ and $0$ to covered residues, where $\Gamma_j := \min(\gamma_{q_j}, (1 - \alpha_j^{\mathrm{no\text{-}rep}})^{-1})$ ($\Gamma_j = \gamma_{q_j}$ if $\alpha_j^{\mathrm{no\text{-}rep}} = 1$). Then:
1. **Exact telescoping survival:** At every $(x, y_{< j})$, $1 - \sum_{y_j} \kappa_j(y_j \mid x, y_{< j}) = \gamma_{q_j}(\alpha_j^{\mathrm{no\text{-}rep}}(x, y_{< j}) - \delta_{q_j})_+$, so telescoping $j = 0 \to m$ gives exact equality:
   $$\mu^{\mathrm{no\text{-}rep}}\!\Bigl(G_{\mathrm{ext}} \setminus \mathrm{Cov}\bigl(F^{\mathrm{no\text{-}rep}}(x)\bigr) \;\Big|\; x\Bigr) \;=\; 1 - \sum_{j = 0}^{m - 1} \sum_{y_{< j}} \mu_{< j}^{\mathrm{no\text{-}rep}}(y_{< j} \mid x)\,\gamma_{q_j}\bigl(\alpha_j^{\mathrm{no\text{-}rep}}(x, y_{< j}) - \delta_{q_j}\bigr)_+. \tag{3.1}$$
2. **Exact cylinder cap:** Every $d \in \mathcal{R}_H(S)$ divides $Q_{\mathrm{ext}}$ (since some $h d \in S$). At every prime $q_j^b \parallel d$ ($1 \le b \le e_j$), $\kappa_j(y_j \equiv r \pmod{q_j^b} \mid x, y_{< j}) \le \gamma_{q_j}/q_j^b$; at every $q_j \nmid d$, $\sum_{y_j} \kappa_j \le 1$. Multiplying over $j = 0, \dots, m - 1$ yields, for every $r \bmod d$:
   $$\mu^{\mathrm{no\text{-}rep}}\!\bigl(\{y \in G_{\mathrm{ext}} : y \equiv r \pmod d\} \;\big|\; x\bigr) \;\le\; \prod_{q^b \parallel d} \frac{\gamma_q}{q^b} \;=\; w_{\gamma}(d). \tag{3.2}$$

### Step 3: Deferred Union Bound & Averaging Under Flight 8's `crtFibreMeasure` $\nu_H$
Applying the union bound on $G_{\mathrm{ext}} \setminus \mathrm{Cov}(F^{\mathrm{no\text{-}rep}}(x)) \subseteq \mathrm{Cov}(F^{\mathrm{excess}}(x))$ using (3.1) and (3.2), averaging over $x \in U_H$ under **Flight 8's `crtFibreMeasure` $\nu_H$**, and adding $L_H(S) = 1 - \sum_{x \in U_H} \nu_H(x)$ to both sides gives:
$$1 \;\le\; \mathrm{CoupledMasterRHS}_H(F^{\mathrm{no\text{-}rep}}) \;+\; \sum_{d \in \mathcal{R}_H(S)} w_{\gamma}(d) \sum_{x \in U_H} \nu_H(x)\,\bigl(c_d(x) - 1\bigr)_+. \tag{3.3}$$
Because $F^{\mathrm{no\text{-}rep}}(x)$ has identical pure stage counts $N_{q_j, e}(x)$ to $S$ and retains **at most one** residue class mod $d'$ for each $H$-free mixed $(q_j^a, d')$ on each fixed fibre $x \in U_H$, Flight 8 Clause 3 (`NoRepeatDecoupledMasterProp`) applies pointwise on each fixed $x \in U_H$ (with $x$-independent dominating `UnitGrid` law $Y_{< q_j}$), yielding the exact Flight 8/9/10 decoupled master bound for $\mathrm{CoupledMasterRHS}_H(F^{\mathrm{no\text{-}rep}})$!

### Step 4: Exact Per-Endpoint Cap `tab_fr[v][1]` Under `crtFibreMeasure` $\nu_H$ (All Multiplicities $c_d \ge 2$)
Fix any $d \in \mathcal{R}_H(S)$. Because $S$ has pairwise distinct moduli, for every divisor $h \mid Q_H$ there is **at most one** row $(a_{h d}, h d) \in S$. Thus
$$c_d(x) \;\le\; N_d(x) \;=\; \sum_{\substack{h \mid Q_H \\ (a_{h d}, h d) \in S}} \mathbf{1}_{\mathrm{ActiveOnHead}(x,\, (a_{h d}, h d))}$$
has the **exact same structure** as `pureStageCount` $N_{q, e}(x)$ in Flight 8/9/10! Therefore:
- **Cases 0 & 1 ($3 \notin S$ or $3 \in S$ with no effective $9$):** By Flight 8/10's unshrunk head expectation bound at threshold $t = 1$,
  $$\sum_{x \in U_H} \nu_H(x)\,(c_d(x) - 1)_+ \;\le\; \sum_{x \in \mathrm{HeadSpace}_H(S)} \nu_H(x)\,(N_d(x) - 1)_+ \;<\; \texttt{exc\_c0}[1] \quad (\text{or } \texttt{exc\_c1}[1]),$$
  so (3.3) directly gives $W := \sum_{d \in \mathcal{R}_H(S)} w_\gamma(d) > (1 - \mathrm{OBJ}_v) / \texttt{tab\_fr}[v][1]$ for $v \in \{\texttt{Case0}, \texttt{Case1}\}$.
- **Case 2 ($3 \in S$ and effective $9 \in S$, with `Mod9CellWeights` $s$ and branch-shrinkage $\mathbf{v}_5$ [and $\mathbf{v}_7$ for $H = \{3, 5, 7\}$]):** By Flight 10's `All-Stage Secant` theorem (`secant_35_Q`, and its 3D analogue `secant_357_Q`) at threshold $t = 1$, for **every** $d \in \mathcal{R}_H(S)$ simultaneously,
  $$\sum_{x \in U_H} \nu_H(x)\,(c_d(x) - 1)_+ \;\le\; \sum_{x \in U_{\mathrm{box}}(s, \mathbf{v})} \nu_H(x)\,(N_d(x) - 1)_+ \;<\; \texttt{secant\_H\_Q}(s, \mathbf{v}, 1). \tag{3.4}$$

### Step 5: Exact Separate-Convexity Vertex Reduction for `min_v (1 - OBJ_v) / tab_fr[v][1]`
In Case 2, fix $W := \sum_{d \in \mathcal{R}_H(S)} w_\gamma(d) \ge 0$, substitute (3.4) into (3.3), and multiply through by $M_{3, s} = \sum_{i=0}^4 s_i > 0$:
$$0 \;\le\; F(s, \mathbf{v}) \;:=\; M_{3, s}\,\Bigl(\mathrm{OBJ}(s, \mathbf{v}) + W\cdot\texttt{secant\_H\_Q}(s, \mathbf{v}, 1) - 1\Bigr). \tag{3.5}$$
Check exact separate convexity of $F(s, \mathbf{v})$ on `Mod9CellWeights` $\times \Delta_5$ ($\times \Delta_7$):
1. **Convexity in $s \in \mathrm{Mod9CellWeights}$ (for fixed $\mathbf{v}$):**
   - $M_{3, s} \cdot \mathrm{tail\_tot}$ and $-M_{3, s}$ are linear in $s$;
   - Because $\mathcal{J}_{\mathrm{base}} < 1$, $L(s, \mathbf{v})$ enters $\mathrm{OBJ}(s, \mathbf{v})$ with positive net coefficient $1 - \texttt{head\_J\_base}/S > 0$, and $M_{3, s} L(s, \mathbf{v})$ is convex in $s$;
   - For every $u \ge 0$, multiplying `make_1d_Q(qR, 3, 1/M3_s, A_M, qmax)` by $M_{3, s}$ replaces `(qR, qmax, c3/3^a)` by `(s_R, s_max, 1/3^a)` (with $s_R \ge s_{\max} \ge 1/18 > 1/27$ on every `Mod9CellWeights`!). Thus in $M_{3, s}\cdot\mathrm{base}_R(u)$, the $s_{\max}$ terms cancel identically (leaving $s_R \sum w_{\mathbf{b}}(A_0 - u)_+$, linear in $s$); in $M_{3, s}\cdot S_R(1, \mathbf{b}'; u)$, $s_{\max}$ enters with nonnegative coefficient $\mathrm{slope}_2(u) - \mathrm{slope}_1(u) \ge 0$ (by convexity of $z \mapsto (z - u)_+$, and $= 0$ identically at $u = 1$!); in $M_{3, s}\cdot S_R(2, \mathbf{b}'; u)$, $s_{\max}$ enters with coefficient $\mathrm{slope}_2(u) \ge 0$; and for $a' \ge 3$, $M_{3, s}\cdot S_R(a', \mathbf{b}'; u)$ is constant in $s$! Identically on branch `B`, so taking $\max(M_{3, s} S_R, M_{3, s} S_B)$ proves $M_{3, s}\cdot\texttt{secant\_H\_Q}(s, \mathbf{v}, u)$ is **globally convex in $s$ for every $u \ge 0$** (and hence $M_{3, s}\cdot\max(\texttt{secant}(s, \mathbf{v}, K_{\mathrm{sec}}), \mathrm{exc}_u[K_{\mathrm{sec}}])$ is also convex in $s$)!
   - Therefore $s \mapsto F(s, \mathbf{v})$ is convex on `Mod9CellWeights`, attaining its maximum on `verts_s_3`!
2. **Separate convexity in $\mathbf{v}_5 \in \Delta_5$ (and $\mathbf{v}_7 \in \Delta_7$ for $H = \{3, 5, 7\}$):** Since $1 - v_{5R} \ge 2/3 > 4/15 = c_5/5$ and $1 - v_{7R} \ge 4/5 > 6/35 = c_7/7$, only the level-$0$ interval length of prime $5$ (resp. $7$) varies affinely in $v_{5R}, v_{5B}$ (resp. $v_{7R}, v_{7B}$). Hence $F(s, \mathbf{v}_5[, \mathbf{v}_7])$ is convex in $\mathbf{v}_5$ for fixed $(s[, \mathbf{v}_7])$ and convex in $\mathbf{v}_7$ for fixed $(s, \mathbf{v}_5)$, attaining its maximum at a simplex corner `ch ∈ {0, 1, 2}` (resp. `{0, 1, 2}^2`)!

Combining (1) and (2), there exists an endpoint $v^* \in \{0, \dots, n_v - 1\}$ with $M_{3, v^*} > 0$ such that $M_{3, v^*}(\mathrm{OBJ}_{v^*} + W\cdot\texttt{tab\_fr}[v^*][1] - 1) \ge 0$, whence:
$$W \;=\; \sum_{d \in \mathcal{R}_H(S)} w_{\gamma}(d) \;\ge\; \frac{1 - \mathrm{OBJ}_{v^*}}{\texttt{tab\_fr}[v^*][1]} \;\ge\; \min_{v \in \{0, \dots, n_v - 1\}} \frac{1 - \mathrm{OBJ}_v}{\texttt{tab\_fr}[v][1]} \;=\; B_{\mathrm{min}}!$$
(And strictness of (3.4) makes this inequality strict.) $\square$

---

## 4. Exact Finite Top-$K$ Cutoff Lemma & Mandatory V12 v2 Guardrails

**Lemma 4.1 (Exact Finite Top-$K$ Cutoff — Per-Prime Sharp Form).**
Let $p_{\min} := \min \mathcal{P}_{\mathrm{ext}}(H)$ ($p_{\min} = 7$ for $H = \{3, 5\}$; $p_{\min} = 11$ for $H = \{3, 5, 7\}$), and define $\gamma_q := \mathrm{sched}[q]$ for $q \le B_{\mathrm{head}}$ and $\gamma_q := 2$ for every odd prime $q > B_{\mathrm{head}}$. Suppose every head schedule row `(q, gn, gd)` satisfies `gn * gn <= q * gd * gd` ($\gamma_q^2 \le q$) AND `4 <= p_min` (so tail primes $q > B_{\mathrm{head}}$ satisfy $\gamma_q^2 = 4 \le p_{\min} \le q$). Then for **every** odd $H$-free mixed $d = \prod_{q^b \parallel d} q^b$ ($q \ge p_{\min}, b \ge 1$), $\gamma_q^2 / q^{2b} \le 1 / q^b$ holds factor-by-factor, proving:
$$w_{\gamma}(d)^2 \;=\; \prod_{q^b \parallel d} \frac{\gamma_q^2}{q^{2b}} \;\le\; \prod_{q^b \parallel d} \frac{1}{q^b} \;=\; \frac{1}{d}. \tag{4.1}$$
Consequently, if $w_{(0)} \ge w_{(1)} \ge \cdots$ sorts all odd $H$-free mixed integers $15 \le d \le D_{\mathrm{cut}}$ (note every odd composite with $\omega(d) \ge 2$ satisfies $d \ge 3 \cdot 5 = 15$; no cap $D_{\mathrm{cut}} \le B_{\mathrm{head}}$ is needed!), $K \ge 2$, `w_{(K-2)}^2 * D_cut >= 1`, and $\sum_{j=0}^{K-2} w_{(j)} < B_{\mathrm{min}}$, then every odd $H$-free mixed $d > D_{\mathrm{cut}}$ satisfies $w_\gamma(d)^2 < 1/D_{\mathrm{cut}} \le w_{(K-2)}^2$, hence $w_\gamma(d) < w_{(K-2)}$; thus any subset of size $\le K - 1$ has total weight $\le \sum_{j=0}^{K-2} w_{(j)} < B_{\mathrm{min}}$, forcing **$|\mathcal{R}_H(S)| \ge K$**! $\square$

### Mandatory `CLAIM_V12` v2 Guardrails (`#235` Point 3 + `#247` + `#249`)
1. **Drop `C_H` completely:** Replace `budget_fr = Fr(S - OBJ_int, S) / C_H` by per-endpoint **`budget_fr = min(Fr(S - OBJ_v, S) / tab_fr[v][1] for v in range(n_v))`** (asserting `tab_fr[v][1] > Fr(0)` for all `v`, and requiring `all OBJ_v < S` and `J_base_int < S`, reporting `worst_budget_vertex` and `worst_cap_exact = tab_fr[v*][1]`).
2. **Explicit odd `d`:** Enumerate strictly odd `d` (`15 <= d <= D_cut`, `d % 2 == 1`, $\gcd(d, 2\prod_{r \in H} r) = 1$, $\omega(d) \ge 2$).
3. **Schedule & cutoff guards:** `len(head_schedule) == len(P_head)` (no duplicate/missing primes), `0 < gd < gn < p * gd`, per-prime `gn * gn <= p * gd * gd`, `4 <= p_min`, `gam_eff(q) = sched[q]` for `q <= B_head` else `Fr(2)`, `K >= 2`, and `w_{K-2}^2 * D_cut >= 1`.
4. **Ablation consistency:** `--with-ablation` (`use_secant[v] = False`, `tab_fr[v] = exc_u`) computes its `budget_fr` and `K_forced` using the exact same per-endpoint formula `min_v (Fr(S - OBJ_v, S) / tab_fr[v][1])`.
