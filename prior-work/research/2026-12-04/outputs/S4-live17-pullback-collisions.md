# A live 17 digit forces a merger of numerical moduli

In a cap-four donor, consider a live digit $r$ modulo 17, meaning no bare 17 class uses that digit. Let $t_r$ count the actual classes modulo 289 on that digit. If $t_r\le2$, there is a modulus $m>1$ coprime to 17 for which the classes at $m$ and $17m$ together induce at least five distinct residues modulo $m$ on the progression $r+17\mathbb Z$. This uses the previously derived restriction that a cap-four donor requires at least three actual bare classes at 17. [Pure-17 restriction](S4-pure17-mass.md)

There are at least twelve such live digits in every putative donor. If four bare 17 classes are present and the effective 289 classes are distributed two and two, all thirteen live digits require a merger. The three pairs based at $11$, $13$ and $143$ serve at most twelve of them, because the total inventory at $187$, $221$ and $2431$ is at most twelve. Therefore some other numerical pair $m,17m$ must overflow. With exactly three bare 17 classes the same extra-pair conclusion follows because there are at least thirteen digits with $t_r\le2$.

## Affine restriction and distinct residues

Substitute $x=r+17k$ in every original congruence $x\equiv a\pmod d$.

- If $17\nmid d$, its image is one class at modulus $d$, with residue $17^{-1}(a-r)\bmod d$. This map is a bijection of residue classes at that modulus.
- If $17\mid d$ and $a\not\equiv r\pmod{17}$, the image is empty.
- If $d=17m$ and $a\equiv r\pmod{17}$, the image is $k\equiv(a-r)/17\pmod m$. For fixed $r$ this is a bijection from the original classes at $17m$ agreeing with $r$ onto residues modulo $m$.

The third case can give modulus one only for $d=17$. The live-digit hypothesis excludes that case. The remaining induced classes still cover every integer $k$, and their moduli stay coprime to 210. For an induced modulus divisible by 17 the only possible source is its 17-fold multiple, so it retains cap four. In particular the bare-17 inventory in the induced family is exactly $t_r$. For an induced modulus $m$ coprime to 17 the only possible sources are $m$ and $17m$.

Write $b_m$ for the number of original residues modulo $m$. Let $e_{r,m}$ count the original classes at $17m$ with digit $r$ whose residue modulo $m$ is outside those $b_m$ residues. The induced count is exactly $b_m+e_{r,m}$. Indeed two source classes represent the same induced residue precisely when the lifted class's residue modulo $m$ matches the original class there. Counting the active residues without this correction would count some induced classes twice.

If the induced family obeyed cap four at each modulus, the previous source comparison would force $t_r\ge3$. Thus every live digit with $t_r\le2$ has some pair with $e_{r,m}\ge5-b_m$. For fixed $m$, the sets of lifted rows counted at distinct digits are disjoint. Hence the number of overflow digits served by this pair is at most $\lfloor b_{17m}/(5-b_m)\rfloor$, where $b_{17m}$ is its original total count. Every pair serves at most four digits. The lower bound of twelve uses at least thirteen live digits and at most one digit with $t_r\ge3$. There are at least three different pairs in any donor and at least four different pairs when there are thirteen overflow digits.

## Controls and scope

One numerical pair can overflow on four different digits. For example, take four ordinary residues at 11 and four lifted classes at 187 that share one new residue at 11 and use four distinct 17 digits. Conversely one active 187 row whose 11 residue matches an ordinary row gives zero new residues. An ordinary modulus with just one original class can still overflow if all four lifted rows are new on one digit. These finite rosters test the local counting claims.

The closest prior-art hit concerns reduced-label collisions for distinct odd covers under restrictions by an odd $Q$. The present use allows repeated moduli at cap four, works on a specified live progression, and feeds the inherited bare-17 inventory into the source restriction. [Prior weighted-restriction criterion](C:/Users/researcher/code/erdos7-library/_statements/final.json:13260)

```powershell
python -B -I -X utf8 work/private-root-balance/check-live17-pullback.py outputs/S4-live17-pullback-native.json
```

The native run exited `0` and checked 105,910 literal affine equivalences and 630 finite capacity controls. [Checker](../work/private-root-balance/check-live17-pullback.py), SHA-256 `76c37877f1faffa444fdf73e6697323581b4e7cba40f39c75fee95083aa87023`. [Receipt](S4-live17-pullback-native.json), SHA-256 `488e2dca4023feaF8199a482df3ab89450a34aec32c84407a793397f27004ca8`.

The general counting proof above is elementary. The implication for a donor is conditional on the archived bare-17 comparison. A Lean formalization and cross-family review of this new pullback argument remain outstanding. The private investigation ended before either was launched.
