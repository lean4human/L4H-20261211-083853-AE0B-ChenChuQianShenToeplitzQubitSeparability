# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are symmetric multiqubit states with real Toeplitz Dicke matrices fully separable?

## Original statement

    For every integer $d\ge 2$, is every density matrix $\rho$ on $(\mathbb C^2)^{\otimes d}$ whose range lies in the symmetric subspace and whose Dicke matrix has the real Toeplitz form below fully separable?

## Source or original work

    Lin Chen, Delin Chu, Lilong Qian and Yi Shen. Separability of completely symmetric states in a multipartite system. Physical Review A 99, 032312 (2019). DOI 10.1103/PhysRevA.99.032312. In the fixed preprint arXiv:1812.04182v4 of 28 December 2018, Section Five, subsection D, Conjecture Two and Equations One Hundred Six and One Hundred Seven, page fourteen. Section Six, Conclusion, item one, repeats the question on the same page.

## Definitions and assumptions

    A density matrix is positive semidefinite and has trace one. Full separability means that the density matrix is a finite convex combination of projectors onto tensor products of unit local complex vectors. The weights are strictly positive real numbers and sum to one.
    
    For each $0\le j\le d$, the unit Dicke vector $D_{d,j}$ is the equal superposition, with positive amplitudes, of the computational basis words of length $d$ that contain exactly $j$ zeros. The real Toeplitz hypothesis means precisely that $\rho$ can be written as
    
    $$
    \rho=\sum_{i,j=0}^{d}a_{|i-j|}\,|D_{d,i}\rangle\langle D_{d,j}|,\qquad a_0,\ldots,a_d\in\mathbb R.
    $$
