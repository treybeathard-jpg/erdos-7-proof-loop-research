# Review of Carbon’s joint 3–5 block calculation

The exact rational replay reproduces all eight scalar rows and the displayed two-row comparison. The joint comparison narrows the cases where this method leaves the first eight odd primes open. Schroeder’s separate rank-nine theorem already excludes every support of at most eight primes, with unrestricted exponents. Erdős #7 remains open. [Scalar method and its ceiling, Theorem 1.3 and equations (26)–(31)](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf) · [Rank-nine proof and certificate](https://michaelschroeder.ai/research/NinePrimeSupport/companion)

## Exact arithmetic and the remaining region

The replay uses the displayed order and thresholds, adjusts the ending weight at the relevant 5-stage index, and sums both affine tails exactly. It gives baseline $1.083576259499\ldots$, no $5$ $0.897703009968\ldots$, no $9$ $0.898741562731\ldots$, no $15$ $0.902079933236\ldots$, and neither $27$ nor $45$ $0.958294133139\ldots$. Omitting only $27$, $45$, or $25$ gives $1.013466546932\ldots$, $1.024317000240\ldots$, and $1.042402834123\ldots$, respectively. The direct $15$-excision value at $K=2$ also reproduces, at $0.799758343412\ldots$.

At fixed $\phi_1$, each branch of $J$ decreases in $\phi_2$, so the bounding edge is $\phi_1+\phi_2=3/2$. The exact crossing on its right branch is

$$
x_*=\frac34+\frac{\frac32\bigl(1-J(3/4,3/4)\bigr)}{u_2^{\rm full}(2)-u_2^{\rm full}(1)}
=0.845368596501\ldots .
$$

The finite case has $\phi_1+\phi_2>3/2$. The region where the comparison reaches one includes finite configurations away from the extreme corner. For example, the pure rows $0\bmod3,\ 2\bmod9,\ 5\bmod27$ give disjoint deletions in the digit opposite $15$ if $15$ is in digit 1. Here $(\phi_1,\phi_2)=(1,5/9)$ and $J=1.047269444062\ldots$. The balanced benchmark $J(3/4,3/4)=0.948454515778\ldots$ is a numerical control. Once $9$ must meet a live digit, that digit has survivor density at most $2/3$.

The concentration statement uses both deletion budgets. In the right branch, $J\ge1$ requires $a(1-\phi_1)+b(1-\phi_2)\ge a(1-x_*)+b(x_*-1/2)$, where $a=1-u_2^{\rm full}(2)$ and $b=1-u_2^{\rm full}(1)>a$. Bound the two actual losses by their separate raw budgets $u_1,u_2$. With $u_1+u_2<1/2$, this forces $u_2/(u_1+u_2)>2x_*-1=0.690737193002\ldots$. Overlapping pure cylinders can make the actual losses smaller than those budgets.

## The split used by the reported minimax

At $d=1$, take $15$ with residue $1\bmod15$ and $21$ with residue $2\bmod21$, together with a shared depth-zero label $35$. Both branches contain prefix types $0,1$, so $K_1(1)=K_2(1)=2$ and their sum is $4$, while the proposed split requires $d+2=3$. Labels partition between digits, but an exponent depth can occur in both branches. The restricted integer and continuous minimax values therefore do not bound arbitrary legal families.

The chain and Boolean LP optima, flattened optimum, and four-column value were left unreplayed because the attachment supplies no corresponding full programs or certificates. At the reported corner with $\lambda_1=2/3$, the analytic $J$ bound is $1.083576259499\ldots$, below both reported LP optima. The finite cutoffs or tail bounds would need to be reconciled before comparing these as optima of the same model.

Run `py -B -I outputs/check_carbon_joint_block.py` from the workspace. It checks the scalar and joint comparison numbers and the index counterexample. [Exact rational replay](check_carbon_joint_block.py)
