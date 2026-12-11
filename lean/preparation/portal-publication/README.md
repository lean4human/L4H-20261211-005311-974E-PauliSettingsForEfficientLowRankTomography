# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The number of Pauli settings for asymptotically efficient low-rank tomography

## Original statement

    Let $n$ be a positive integer, set $d=2^n$, and take $1\le r<d$. Fix any density matrix $\rho=P/r$ on $n$ qubits, where $P$ is an orthogonal projection of rank $r$. Draw a design $S=(s_1,\ldots,s_k)$ by choosing $k$ product Pauli settings independently and uniformly from $\{X,Y,Z\}^n$, with replacement. Let $I_S$ be the average Fisher information over the draws, and let $\bar I$ be the average over all $3^n$ Pauli settings, both at $\rho$ in the local rank-$r$ model. Let $G$ be the local Frobenius metric.
    
    For every $0<\varepsilon<1$, does there exist $C_\varepsilon>0$ such that for every $0<\delta<1$, all integers $n,r,k$ in the stated ranges with $k\ge1$, and every such $\rho$, the following holds? Write $D=2rd-r^2-1$. Whenever
    $$
    k\ge C_\varepsilon(r+1)\log(2D/\delta),
    $$
    the probability over $S$ that $I_S$ is invertible and
    $$
    (1-\varepsilon)\operatorname{Tr}(\bar I^{-1}G)
    \le \operatorname{Tr}(I_S^{-1}G)
    \le (1+\varepsilon)\operatorname{Tr}(\bar I^{-1}G)
    $$
    is at least $1-\delta$.

## Source or original work

    Anirudh Acharya, Theodore Kypraios and Mădălin Guţă, Statistically efficient tomography of low rank states with incomplete measurements, New Journal of Physics 18 (2016), 043018. DOI 10.1088/1367-2630/18/4/043018. The last paragraph of Section 6 on page 12 of arXiv:1510.03229v2 poses the question. Section 4.1 on pages 9–11 specifies the Pauli design used for the concentration comparison. Theorem 4.1 on page 8 and the final equation in Appendix A give the comparison for random orthonormal bases.

## Definitions and assumptions

    The local model allows all rank-$r$ perturbations at $\rho$. Its real tangent space consists of the Hermitian matrices $v$ with $\operatorname{Tr}(v)=0$ and $(1-P)v(1-P)=0$, with inner product $\operatorname{Re}\operatorname{Tr}(vw)$. In any Frobenius-orthonormal real basis $(v_a)$ of this space, $G$ is the identity.
    
    For setting $s$ and complete joint outcome $o\in\{+1,-1\}^n$, let $P_o^s$ be the tensor product of the corresponding single-qubit Pauli eigenprojections. Write $p_\rho(o\mid s)=\operatorname{Tr}(\rho P_o^s)$. Sum over outcomes of positive probability to obtain the pointwise Fisher information.
    $$
    I(\rho\mid s)_{ab}=\sum_{o:\,p_\rho(o\mid s)>0}
    \frac{\operatorname{Tr}(v_aP_o^s)\operatorname{Tr}(v_bP_o^s)}
    {p_\rho(o\mid s)}.
    $$
    The displayed Fisher formula in the source leaves the zero-probability convention implicit. Each occurrence of a sampled setting contributes equally to $I_S=k^{-1}\sum_{j=1}^k I(\rho\mid s_j)$, and $\bar I=3^{-n}\sum_s I(\rho\mid s)$. The full average is invertible on the tangent space because the full set of product Pauli measurements is informationally complete and an outcome of probability zero has zero first derivative along every tangent. Singular sampled matrices count as failures. The trace inequalities compare the leading asymptotic mean squared errors at the same total sample size.
