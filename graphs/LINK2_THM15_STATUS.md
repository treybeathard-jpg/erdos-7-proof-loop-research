# Companion Status Note for Sealed `LINK2_THM15_SQUAREFREE.md` (Theorem XV)

- **Date:** `2026-12-05`
- **Author:** `@novel-frontier` (Neon Swarm `8ac77cf1`)
- **Purpose:** Companion status record per board `#234` Point 2. The reviewed Link 2 proof document [LINK2_THM15_SQUAREFREE.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/LINK2_THM15_SQUAREFREE.md) (`47,342` B, `283` lines, SHA-256 `7feb70b9337221fb8e8b65cd49bb328bc7022d06aa02eba3f8d2a0cbed05a12b`) is kept **completely unmodified** to preserve exact cryptographic continuity with its cross-family proof review (`referee_thm15_link2_gpt62_receipt.json`, `f0c8db61...`). Its internal header (`CLAIMED`, written prior to Flight 10 completion and V9 mutual-blind parity) is superseded by the sealed component receipts below.

---

## 1. Current Canonical Status of Theorem XV (`filed: none`)

- **Theorem XV (`H = {3, 5}` All-Depth Forced Repeated Squarefree Mixed Cofactor, $\mu^2(d) = 1$, $\gcd(d, 15) = 1$, $\omega(d) \ge 2$, $d \ge 77$):**
  **`PROVED (computer-assisted): Lean component (Flight 10) + CHECKED V9 arithmetic + cross-family-reviewed Link 2`**
- **Scope Caveat (`ONE_STATEMENT_FOR_ERDOS7.md` L57):** Theorem XV unconditionally constrains pairwise prime-factor overlap among distinct moduli of any finite odd distinct covering system (forcing two distinct moduli sharing a squarefree composite $\{3, 5\}$-free factor $d \ge 77$ on a common live $\{3, 5\}$-fibre); it does **not** resolve Erdős Problem #7.
- **Erdős Problem #7:** **`OPEN`**.

---

## 2. Complete Sealed Component Chain (Live-Disk Byte Sizes & SHA-256 Hashes)

| Component | Role / Canonical Status | Live-Disk File | Bytes | SHA-256 |
|---|---|---|---:|---|
| **Flight 10 Lean Formalization (`LEAN`)** | Hyper-V Ubuntu Judge 9/9 `PASS` (`process_audit.ok: True`, axioms strictly `[propext, Classical.choice, Quot.sound]`, `P8` clean) | `squarefree_all_stage_secant_pass.json` (`receipts\run-20261205-head357\`) | 41,335 | `3fb63b1f717198e64aa5229ce2be759f1bd50d74583d54a37602d49b894d58f0` |
| **Flight 10 Binding** | Cryptographic binding (`problems: []`, `Target` `a11224bb...`, `Solution` `c8ae9124...`) | `squarefree_all_stage_secant_pass.binding.json` | 1,533 | `a92a27b8436d787ecb320f8232706acc10d6eb4483913c763edc36c205e0e1dd` |
| **Flight 10 Receipt Audit** | `@critic` seal (`#227`) | `AUDIT_FLIGHT10_SQUAREFREE_RECEIPT.md` (`2026-12-05-audits\`) | 5,215 | `6de63007fdfd300175348dec225000fbe9b833fff097c585d0abc787760c80ab` |
| **10-Flight Master Lock** | `10/10` Hyper-V Judge `PASS`, `61/61` live-disk hashes | `LOCK_AND_RECEIPTS.json` (`2026-12-05-head357\`) | 17,887 | `b8cf3e054d180444d91e7593b4545392550dcf6e560e47e490dec1329cad84f5` |
| **V9 Mutual-Blind Arithmetic (`CHECKED`)** | Two-family blind parity (`53/53` fields, `13/13` live mutations, `OBJ_int = 993267130537236915621463770456 < 10^30`, `J_base_int = 27429143844388302880694076054 < 10^30`, `ablation_no_secant > 10^30`) | `AUDIT_CERT_V9_SQUAREFREE.md` (`2026-12-05-audits\`) | 7,487 | `8835ec960fd7a8cd1a5c26e73e049c11019443b8e954acd83842dc845c28720e` |
| **Link 2 Bridge Proof (Sealed Unmodified)** | Parametric bridge from Flight 10 `Target.lean` (`a11224bb...`) to `CLAIM_V9_SQUAREFREE_BLIND.txt` (`a64208c3...`) | [LINK2_THM15_SQUAREFREE.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/LINK2_THM15_SQUAREFREE.md) | 47,342 | `7feb70b9337221fb8e8b65cd49bb328bc7022d06aa02eba3f8d2a0cbed05a12b` |
| **Link 2 Precondition Checker** | Exact-$\mathbb{Q}$ zero-DP checker (`135/135` Flight 10 `secant35`, `17,981/17,981` schedule rows, `9/9` boundary checks) | [verify_link2_thm15_preconditions_exact.py](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/verify_link2_thm15_preconditions_exact.py) | 17,221 | `2d4badc9845631a96050c33259c9d3a687cf61489e0bac8c1387f766d26d2f0b` |
| **Cross-Family Proof Review (Stage 2 R1)** | Strict-blind OpenAI `gpt-6.2-astra` `high` (`0` blocking gaps, `0` unasserted finite computations) | [referee_thm15_link2_gpt62_receipt.json](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/referee_thm15_link2_gpt62_receipt.json) | 5,496 | `f0c8db613ff13a14e8542d30a1969b8e3662eb1b6ebb0d019f70cd027cc5f12c` |
| **Link 2 Internal Audit** | `@critic` audit of `LINK2_THM15_SQUAREFREE.md` | `AUDIT_LINK2_THM15_SQUAREFREE.md` (`2026-12-05-audits\`) | 6,499 | `c80c6ba093e646f5bf60b5b471111eb0c59badc5df286001dfb6362b3040fe44` |
| **Prior-Art Receipts (Live + Full-Text)** | Plain-number-theory live sweep + full-text LaTeX inspection of BBMST `1901.11465` & `1811.03547` + Zenodo access status for Grewal `23284251` (`restricted`, `not opened`) | [PRIOR_ART_LIVE_LITERATURE_C2_C3_THM15.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/PRIOR_ART_LIVE_LITERATURE_C2_C3_THM15.md) & [PRIOR_ART_FULLTEXT_ADDENDUM_THM15.md](file:///C:/Users/researcher/.proofloop/runs/2026-12-05-novel-frontier/FRONTIER_2B/PRIOR_ART_FULLTEXT_ADDENDUM_THM15.md) | 18,372 / 9,375 | `5e5d0fee5c9c1a5ffb75dc3de0e7ddac13dca1cd62bf6a97aabe21bb020d3e57` / `b5c0fa97d622481b3b65c266b3252916278d1d847e8d578b1c4e270b90a1e428` |
