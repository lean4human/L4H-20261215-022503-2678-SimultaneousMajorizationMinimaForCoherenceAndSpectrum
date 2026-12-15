# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the coherence vector and spectrum simultaneously attain the majorization minimum?

## Original statement

    Do there exist an integer $d\ge 2$ and a quantum state $\rho$ on a complex Hilbert space of dimension $d$ for which the coherence vector and the spectrum both equal the bottom element of the majorization lattice?
    $$
    \nu(\rho)=\mathbf{0}_d=\lambda(\rho),\qquad \mathbf{0}_d=(1/d,\ldots,1/d).
    $$

## Source or original work

    Yanet Alvarez, Marcelo Losada, Mariela Portesi and Gustavo M Bosyk, “Complementarity between quantum coherence and mixedness: a majorization approach,” Communications in Theoretical Physics 75(5), 055102 (2023), DOI 10.1088/1572-9494/acc92f. Journal and PDF page 4, Section 3.1, the question immediately before Lemma 1.

## Definitions and assumptions

    Fix an incoherent orthonormal basis in each dimension. The state $\rho$ is positive semidefinite and has trace one. Write $\lambda(\rho)$ for its eigenvalues in decreasing order, with multiplicity.
    
    For each finite decomposition $\rho=\sum_j p_j\lvert\psi_j\rangle\langle\psi_j\rvert$, the weights $p_j$ are nonnegative and sum to one, and the vectors $\psi_j$ have norm one. Sort each vector of squared coordinate moduli in decreasing order before taking its weighted average with the other sorted vectors. The coherence vector $\nu(\rho)$ is the least upper bound, under majorization, of the set of all these averages among decreasing probability vectors. A decreasing probability vector $v$ majorizes $u$ if every initial partial sum of $v$ is at least the corresponding sum of $u$.
