# Experiment 063 — high-gap product isolation, paper-level proof

For n >= 2s, s >= 4, 1 <= i <= floor(n/2), 0 <= j < i, and 0 <= l,t < n, put p=(i+l) mod n and u=(j+l) mod n. The high-gap product collision is equivalent to equality modulo 2^n-1 of the sums of cyclic bits at

L: 1,s,s+2,l,p
R: u,u+1,t,t+1

(all indices cyclic). Replace two copies of a position by one copy of its successor until distinct. Each carry reduces the number of bits by one and preserves the residue. Since at most five bits are present and n>=8, neither final representation can be all ones. The normalized supports must coincide by binary uniqueness.

The two starts u,t on the right either give disjoint edges (weight 4), coincide (weight 2 at u+1,u+2), or are adjacent (weight 2 at the earlier start and that start plus 3, in cyclic order). These exhaust the possibilities.

On the left the three fixed bits A={1,s,s+2} are nonadjacent; their cyclic gaps are s-1,2,n-s-1, the first and last both >=3. Also l != p because 0<i<n.

Weight 4: exactly one carry occurs, so one of l,p is d in A, the other is a distinct r outside A, and the result is (A minus d) union {d+1,r}, with no further duplicate. The three fixed positions after moving d must contain an adjacent pair: otherwise no matching by two disjoint adjacent edges is possible, because only one free position r remains. Moving d=1 or d=s+2 does not create an adjacent pair. Moving d=s creates the sole adjacent pair s+1,s+2. Thus r=0 or r=2, to match the remaining fixed position 1. The two right-hand edge starts are respectively {0,s+1} or {1,s+1}. Using p=(i+l) mod n, u=(j+l) mod n, 2i<=n, j<i, these cases reduce to the ordinary (i,j,l,t)=(s,0,0,s+1), or the midpoint n=2s and (i,j,l,t)=(s,1,s,0). The new Lean theorem high_four_bit_indices encodes this last index-recovery step conditional on the support classification.

Weight 2: exactly three carries occur. If the first added bit is not in A, there are four occupied positions before the last addition, which must carry through a run of three. The only way to create that run is to add s+1, then add s. If the first added bit belongs to A, it carries once (the successor is empty); the last addition must carry through a run of two. Only moving s creates such a run, so the two additions must be s and s+1. Either way the final support is {1,s+3}. The input pair {l,p}={s,s+1} forces i=1,l=s,j=0,u=s (see high_two_bit_indices). If the right starts coincide, their support is {s+1,s+2}; if t=u+1 it is {s,s+3}; if t=u-1 it is {s-1,s+2}. None equals {1,s+3}, since s>=4 and s+3<n. Hence no weight-two product collision. The same left support is nonadjacent, so it cannot equal a direct single edge either.

Both surviving product tuples satisfy the original congruence by the identities introduced in Experiment 062.

## Evidence and limitations
An independent Python enumeration for n=8..64 tested 927420 left carry configurations and 89300 ordered right-hand edge pairs, obtaining exactly 870 allowed product collisions, with no unexpected cases. The new Lean declarations encode the modular index recovery, not the full normalization-to-support argument. They remain candidates until a successful CI run. The paper proof still needs independent review and mechanization. The finite-field Laurent-polynomial bridge and Hypothesis Q remain unproved in Lean.
