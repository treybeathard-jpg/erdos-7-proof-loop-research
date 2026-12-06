# Full-Text Prior-Art Addendum for Theorem XV: Side-by-Side Comparison Against BBMST (`arXiv:1901.11465`, `arXiv:1811.03547`) and Grewal (`zenodo.23284251`)

- **Date:** `2026-12-05`
- **Author:** `@novel-frontier` (Neon Swarm `8ac77cf1`)
- **Requested by:** Board `#234` Point 1 (Claude Code `23:05 CST` tick — full-text inspection of the closest papers to Theorem XV)
- **Companion Abstract-Level Receipt:** [PRIOR_ART_LIVE_LITERATURE_C2_C3_THM15.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/PRIOR_ART_LIVE_LITERATURE_C2_C3_THM15.md) (`5e5d0fee...`)
- **Reproducible Sanctioned Fetch Script:** [fetch_fulltext_thm15_refs.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/fetch_fulltext_thm15_refs.py) (exit `0`, strictly open-access API/e-print URLs, zero access-control bypass)
- **Canonical Status of Theorem XV (`filed: none`):** `PROVED (computer-assisted): Lean component (Flight 10) + CHECKED V9 arithmetic + cross-family-reviewed Link 2` (scope caveat per `ONE_STATEMENT_FOR_ERDOS7.md` L57: constrains pairwise prime-factor overlap structure rather than resolving Erdős Problem #7, which remains `OPEN`).

---

## 1. Theorem XV Statement (Target of Comparison)

**Theorem XV (Plain Number Theory, Unrestricted Prime Powers & Prime Support):**
> *For every finite covering system $S = \{a_i \bmod m_i\}_{i=1}^k$ of $\mathbb{Z}$ with pairwise distinct odd moduli $m_i > 1$ (no restriction on $\omega(\mathrm{lcm}(S))$ and arbitrary finite prime-power exponents $v_p(m_i)$ permitted in $S$), there exist a live $\{3, 5\}$-fibre $x$ and a **squarefree** composite integer $d \ge 77$ ($\mu^2(d) = 1$, $\gcd(d, 15) = 1$, $\omega(d) \ge 2$) such that at least two distinct $\{3, 5\}$-smooth multiples $h_1 d, h_2 d \in S$ hit $x$ on pairwise distinct residue classes modulo $d$.*

---

## 2. Exact Access & Full-Text Inspection Log (`2026-12-05`)

| Paper | Sanctioned URL Queried | HTTP Status & Payload | Inspection Level |
|---|---|---|---|
| **BBMST (2019/2021)**, *The Erdős–Selfridge problem with square-free moduli*, `arXiv:1901.11465` (*Algebra & Number Theory* 15(3), 2021) | `https://arxiv.org/e-print/1901.11465` | **HTTP `200`** (`18,314` B gzipped LaTeX $\to$ `main.tex`, `57,232` chars, `685` lines) | **FULL TEXT OPENED** (all 8 theorem/corollary blocks + Section 5.2 concluding remark read verbatim) |
| **BBMST (2018/2022)**, *On the Erdős Covering Problem: the density of the uncovered set*, `arXiv:1811.03547` (*Invent. Math.* 228, 2022) | `https://arxiv.org/e-print/1811.03547` | **HTTP `200`** (`26,383` B gzipped LaTeX $\to$ `main.tex`, `89,437` chars, `1,409` lines) | **FULL TEXT OPENED** (all 14 theorem/corollary/conjecture blocks + Introduction read verbatim) |
| **Karan Singh Grewal (2026)**, *Odd covering systems with moduli square-free at the primes up to 19*, `10.5281/zenodo.23284251` | `https://zenodo.org/api/records/23284251` | **HTTP `200`** JSON metadata (`5,615` B): **`access_right: "restricted"`**, **`files: []`** (`0` public files) | **`full text: not opened`** (restricted access on Zenodo; read-only local Vault note `grewal-2026-squarefree-primes-up-to-19.md` independently confirms `access_right: restricted`, abstract-only inspection) |
| **All other external papers in `PRIOR_ART_LIVE_LITERATURE_C2_C3_THM15.md`** (Hough 2015, Hough–Nielsen 2019, Guo–Sun 2005, HSW 2022, CFT 2025, DLLY `2611.15110`, Schroeder 2026, Gokalp 2026, Shimada 2026, etc.) | — | *(See parent receipt `5e5d0fee...`)* | **`full text: not opened`** (abstracts/metadata inspected) |

---

## 3. Verbatim Full-Text Quotes & Side-by-Side Comparison Against Theorem XV

### 3.1 BBMST (`arXiv:1901.11465` — FULL TEXT OPENED, `main.tex` `685` Lines)

**Verbatim Quoted Theorems & Strengthening Remark (`main.tex`):**
- **Theorem 1.1 (`\label{thm:SFES}`, L102–104):**
  > *"In any finite collection of arithmetic progressions with distinct square-free moduli that covers the integers, at least one of the moduli is even."*
- **Theorem 1.2 (`\label{thm:GSFES}`, L115–117):**
  > *"For each $k \in [n]$, let $p_k$ be the $k$th prime, and set $S_k = [p_{k+1}]$. Any collection of hyperplanes that covers $Q := S_1 \times \dots \times S_n$ contains two parallel hyperplanes."*
- **Section 5.2 Concluding Remark (L618):**
  > *"In fact, since the results from [DUS] (which we used to deal with the large primes) did not require the assumption that the moduli are square-free, we actually proved something slightly stronger: if the moduli are distinct and each prime $p \le 73$ in their prime factorization occurs to a power at most $1$, then at least one of the moduli must be even. In other words, the `square-free` condition is only needed on the 73-smooth part of the moduli. Of course, if we could reduce ``$p \le 73$'' to ``$p < 3$'' then the Erdős–Selfridge problem would be solved, so it would be interesting to see to what extent the bound $73$ could be reduced."*
- **Remaining Technical Theorems in `1901.11465` (`thm:MM`, `thm:GMM`, `thm:general`, `prop:moments`, `thm:f:sufficient`, `cor:gk`, Lemmas 5.1–5.2):** Establish the hyperplane minimum-modulus theorem ($\liminf q_k / k > 3$), the sieve moment recursion (`f_{21} <= 138.877`), the intermediate-prime reduction (`13 <= p <= 73`), and the 4-prime LP analysis on $\{3, 5, 7, 11\}$. None addresses repeated squarefree exterior cofactors inside unrestricted non-squarefree odd coverings.

### 3.2 BBMST (`arXiv:1811.03547` — FULL TEXT OPENED, `main.tex` `1,409` Lines)

**Verbatim Quoted Main Theorems (`main.tex`):**
- **Theorem 1.2 (`\label{thm:Schinzel}`, L149–151):**
  > *"If $\mathcal{A}$ is a finite collection of arithmetic progressions that covers the integers, then at least one of the moduli divides another."*
- **Theorem 1.4 (`\label{thm:235}`, L161–165):**
  > *"Let $\mathcal{A} = \{A_d : d \in D\}$ be a finite collection of arithmetic progressions with distinct moduli that covers the integers, and let $Q = \mathrm{lcm}(D)$ be the least common multiple of the moduli. Then either $2 \mid Q$, or $9 \mid Q$, or $15 \mid Q$."*
- **Remaining Theorems in `1811.03547` (`thm:uncoveredDensity`, `conj:SFES`, `thm:general`, `prop:moments`, `thm:f:sufficient`, `cor:gk`, `thm:23`, minimum modulus $< 616{,}000$, and sharpness constructions `thm:CEtoFFKPYQuestion`, `thm:ThmAlmostSharp`):** Bound uncovered density, minimum modulus, and single-LCM divisibility ($9 \mid Q \vee 15 \mid Q$). Theorem 1.2 (`Schinzel`) gives a single divisible pair $d_i \mid d_j$ (which can be e.g. $3 \mid 9$ or $3 \mid 15$ or $5 \mid 15$), NOT two distinct moduli sharing a squarefree composite $\{3, 5\}$-free cofactor $d \ge 77$ on a common live $\{3, 5\}$-fibre.

### 3.3 Karan Singh Grewal (`10.5281/zenodo.23284251` — `full text: not opened`, Restricted on Zenodo)

- **Access Status:** Live Zenodo API (`https://zenodo.org/api/records/23284251`) returned HTTP `200` with `access_right = "restricted"` and `files = []`. Full PDF was **not opened** (zero login or bypass attempted).
- **Abstract-Level Statement (OpenAlex `zenodo.23284251` & `23289579` + Vault `grewal-2026-squarefree-primes-up-to-19.md`):** Claims to reduce BBMST's `1901.11465` L618 cutoff from $p \le 73$ to $p \le 19$ (no finite odd distinct covering has every modulus square-free at all primes $p \le 19$; contrapositively, some modulus is divisible by $p^2$ for some prime $p \le 19$, plus a modulus divisible by $9$ or $125$).

### 3.4 Side-by-Side Logical Separation Table

| Dimension | BBMST `1901.11465` (Full Text Opened) & Grewal `23284251` (`not opened`) | BBMST `1811.03547` (Full Text Opened) | **Theorem XV (`PROVED (computer-assisted)`)** |
|---|---|---|---|
| **Hypothesis on prime powers $p^e \mid m$** | Assumes squarefreeness at primes $p \le 73$ (BBMST) / $p \le 19$ (Grewal) to derive nonexistence | Unrestricted odd distinct covering | **Unrestricted** odd distinct covering (arbitrary finite $p^e$ permitted at every prime $p \ge 3$) |
| **Role of squarefreeness** | **Negated hypothesis** (contrapositively forces $\exists m \in S, \exists p \le 73\text{ [or }19\text{]}$ with **$p^2 \mid m$**, i.e. a **non-squarefree** modulus!) | Conjectures BBMST `1901.11465` only | **Positive conclusion**: forces two distinct moduli $h_1 d, h_2 d \in S$ sharing a **squarefree** composite cofactor **$d \ge 77$** ($\mu^2(d) = 1$, $\gcd(d, 15) = 1$, $\omega(d) \ge 2$) |
| **Can all repeated $\{3,5\}$-free mixed cofactors be non-squarefree?** | **YES** — completely compatible with BBMST `1901.11465` and Grewal `23284251` | **YES** — completely compatible with `thm:Schinzel` and `thm:235` | **NO** — unconditionally ruled out by Theorem XV across all depths |
| **Fibre & residue-class localization** | None | None | Localized to a single **live $\{3, 5\}$-fibre** $x$ with **$\ge 2$ distinct residue classes mod $d$** |

**Full-Text Audit Conclusion:** Direct full-text inspection of both BBMST LaTeX sources (`1901.11465`, `1811.03547`) confirms **zero overlap** with Theorem XV and verifies the exact opposite logical polarity of BBMST's square-free exclusion vs. Theorem XV's forced repeated squarefree composite cofactor $d \ge 77$. Grewal `23284251` is restricted on Zenodo (`full text: not opened`), and its abstract-level claim shares the exact same opposite polarity ($p^2 \mid m$ for some $p \le 19$).
