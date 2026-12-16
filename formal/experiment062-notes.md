# Experiment 062 — high-gap direct isolation and CI discipline

The failed intermediate push workflows for experiments 058–061 were caused by committing Lean declarations separately from their exact expected axiom list. Future proof changes and audit manifests must be committed atomically. Keep the auditor fail-closed. A passing intermediate or parent revision does not certify a newer revision.

## Direct high-gap exclusion (paper proof, not yet mechanized)

Assume n >= 2s, s >= 4, and 1 <= i <= floor(n/2), 0 <= j < i, 0 <= l < n. Work modulo M = 2^n-1. A direct collision with target -5*2^s-2 would imply

2^((i+l) mod n) + 2^l + 2^1 + 2^s + 2^(s+2) = 3*2^((j+l) mod n) (mod M).

The three initial occupied cyclic positions are 1,s,s+2. They are mutually nonadjacent and only the gap s to s+2 has cyclic length two. Add two arbitrary single bits. A binary carry replaces two equal positions by their cyclic successor. The residue has a unique binary representative unless all n positions are occupied; that ambiguity does not occur here since n >= 8 and there are at most five initial bits.

If the first added bit is at an empty position, there are four occupied positions. A second addition can reduce the final weight to at most two only by carrying through at least three consecutive occupied positions. The only possible run of three is s,s+1,s+2, so the first addition is at s+1 and the second at s. If the first addition is at an occupied position, the initial carry stops after one step and leaves three occupied positions. A second addition reduces the weight to at most two only if it carries through a run of at least two. The only way to create such a run is to move s to s+1, and the second addition must then be at s+1. Both cases yield exactly the positions 1,s+3. These are not cyclically adjacent: s+2 >= 6 and n-s-2 >= 2. The right-hand side has precisely two cyclically adjacent positions. Contradiction.

This proves the direct exclusion at paper level. The link between cyclic carry normalization and bit support still needs formal Lean encoding. Product exclusion (four right-hand bits) is still open in Lean.

## Product witnesses

For the ordinary expected indices (i,j,l,t)=(s,0,0,s+1), the signed exponent is exactly -5*2^s-2. For the midpoint (n,i,j,l,t)=(2s,s,1,s,0), it differs by 2^n-1. The three new Lean declarations are candidates until CI and axiom auditing complete. These identities prove existence, not uniqueness, of the expected product contributions.
