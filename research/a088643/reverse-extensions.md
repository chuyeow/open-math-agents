# What an earlier move tells us about the endgame

Write a state as $(c,S)$, where $c$ is the current entry and $S$ is the finite set of unused positive numbers. A number $d$ can immediately precede $c$ precisely when

$$
d\notin S\cup\{c\},\qquad d+c\text{ is prime},\qquad
d+u\text{ is composite for every }u\in S\text{ with }u>c.
$$

Indeed the preceding unused set must be $S\cup\{c\}$. The displayed tests say exactly that $c$ wins the greedy choice from $d$. This test leaves open whether the preceding state arose from a full interval.

For the exceptional state in the [endgame calculation](endgame.md), take $d=50$. The selected sum is $79$. The larger odd candidates are $35,41,43$, which give the composite sums $85,91,93$. All other larger candidates are even. At the new reverse tip 50 every member of the preceding unused set is smaller. Given any such maximum $a$, choose a prime $p>2a$ and set the next reverse tip to $p-a$. It is larger than $a$, and $a$ is the largest available successor. Repeating gives arbitrarily long legal histories into the very same failure. A fixed depth of lookback can exclude it only with additional restrictions on the earlier values.

There is a stronger obstruction. **Every finite positive state has a reverse extension that eventually includes every positive integer outside its unused set.** For the exceptional state, after following its actual greedy continuation forward to the endpoint, this yields an infinite reverse sequence with image exactly $\mathbb{N}_{>0}\setminus\{1,4\}$. At each step toward its endpoint it obeys the greedy rule, even when 1 and 4 are included among the available choices.

To prove the extension assertion, fix a number $v$ outside $S\cup\{c\}$. If $v$ and $c$ have opposite parity, we can put three new terms $d,e,v$ before $c$ in reverse order. Choose distinct odd primes $r_u>|u-c|+2$, one for each $u\in S$ larger than $c$. Impose $d\equiv-u\pmod {r_u}$ and make $d$ have parity opposite to $c$. The residue class of $d+c$ is a unit modulo $2\prod r_u$. The prime number theorem in this fixed progression gives $\gg_{c,S} H/\log H$ possible $d\in[H,2H]$ with $d+c$ prime, for $H$ sufficiently large. Every forbidden $d+u$ is then a proper multiple of $r_u$.

The numbers $d$ have the parity of $v$. Apply the [common-neighbor estimate](prime-discrepancy.md) with fixed vertex $v$, scale $4H$, and common-neighbor interval $[3H,4H]$. Apart from $O(H/\log^3 H)$ exceptional $d$, there exists an $e$ in this interval with both $e+d$ and $e+v$ prime. Choose a permitted $d$ outside this exceptional set, taking $H$ larger than all the original numbers. The forward moves are $v\to e\to d\to c$. At the first two moves the selected entry is the largest available one. At the last move the congruences exclude every larger candidate.

If $v$ and $c$ have the same parity, first add one large predecessor using the same fixed progression for $d+c$. Its parity is opposite to $v$, so the three-step argument applies from the resulting state. Now repeatedly take $v$ to be the least positive integer that lies outside the current unused set and tip. In reverse each step adds the old tip to the unused set, and all newly selected tips are distinct. After finitely many stages every prescribed integer has either appeared as a tip or belonged to the original unused set. This proves the assertion.

The intermediate values $d,e$ can be chosen arbitrarily large at each stage. In particular these histories can violate the [position bound for ordinary rows](translated-intervals.md) by an arbitrarily large factor. The finite-interval initial condition gives quantitative information that the local reverse rule and cofiniteness alone do not capture.
