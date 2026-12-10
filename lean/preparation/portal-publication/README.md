# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liu et al.’s CZX parent Lindbladian steady-state conjecture on even rings

## Original statement

    Take an even ring of $N\ge 4$ qubits, with site indices read modulo $N$. Let $X=\sigma_x$ be the Pauli bit flip, let $I_N=I_2^{\otimes N}$ be the identity, and set
    $$
    U_{\mathrm{CZX}}^{(N)}=
    \left(\prod_{j=1}^{N}\mathrm{CZ}_{j,j+1}\right)X^{\otimes N},
    $$
    where $\mathrm{CZ}_{j,j+1}$ is the controlled-$Z$ gate on the indicated edge.
    
    Use the renormalization channels $S$ from four sites to two and $T$ from two sites to four given in Example VI.6, Eqs. (139)–(142), with the CZX matrices and weights in Appendix F.1. Put $E=T\circ S$ and let $E_i$ act by $E$ on the ordered cyclic window $i,i+1,i+2,i+3$ and by the identity outside it. The parent Lindbladian of Eq. (F8) is
    $$
    \mathcal L^{(N)}=\sum_{i=1}^{N/2}\bigl(E_{2i-1}-\mathrm{id}\bigr).
    $$
    
    Starting at $\rho_0=2^{-N}(I_N+X^{\otimes N})$, does the evolution converge for every such $N$ as in Eq. (F19)?
    $$
    \lim_{t\to+\infty} e^{t\mathcal L^{(N)}}(\rho_0)=
    2^{-N}\left(I_N+2^{1-N/2}U_{\mathrm{CZX}}^{(N)}\right).
    $$
    The limit is taken in the topology of the complex matrices indexed by the qubit configurations.

## Source or original work

    Yuhan Liu, Alberto Ruiz-de-Alarcón, Georgios Styliaris, Xiao-Qi Sun, David Pérez-García, and J. Ignacio Cirac, Parent Lindbladians for Matrix Product Density Operators, arXiv:2501.10552v2 (2025), Phys. Rev. Research 8, 013210 (2026), DOI 10.1103/1qyd-59z7. Appendix F.2, “a. Evolution”, p. 40, Eq. (F19) and the conjecture immediately following it.

## Definitions and assumptions

    The ring has an even number $N\ge 4$ of qubits with periodic indexing. The initial density matrix is $\rho_0=2^{-N}(I_N+X^{\otimes N})$, with $I_N=I_2^{\otimes N}$ and $X=\sigma_x$.
