# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lower and Simultaneous Equality in the Quaternionic Deutsch Entropic Uncertainty Principle

## Original statement

    For an admissible state $x$, set $u=x\|x\|^{-1}$ by right multiplication by the inverse real norm. Put $p_\alpha=|\langle\tau_\alpha,u\rangle|^2$ and $q_\beta=|\langle\omega_\beta,u\rangle|^2$, and define the continuous Shannon entropies by
    $$
    S_\tau(x)=\int_\Omega -p_\alpha\log p_\alpha\,d\mu(\alpha),\qquad
    S_\omega(x)=\int_\Delta -q_\beta\log q_\beta\,d\nu(\beta).
    $$
    Use natural logarithms and allow infinite entropy. Write $c=\sup_{\alpha\in\Omega,\,\beta\in\Delta}|\langle\tau_\alpha,\omega_\beta\rangle|$, taking the supremum over every index pair.
    
    Show that for every pair of frames and every admissible state, the Deutsch lower bound in (11) is attained,
    $$
    S_\tau(x)+S_\omega(x)=-2\log\!\left(\frac{1+c}{2}\right),
    $$
    if and only if $\dim_{\mathbb H}\mathcal Q=1$, $\|\tau_\alpha\|=1$ for $\mu$-almost every $\alpha$, and $\|\omega_\beta\|=1$ for $\nu$-almost every $\beta$. Whenever the lower bound is attained, the whole chain attains equality, with $\mu(\Omega)=\nu(\Delta)=c=1$ and $S_\tau(x)=S_\omega(x)=0$.
    
    Show that a frame pair admits some admissible state attaining the lower bound exactly when the rank-one and almost-everywhere unit-norm conditions hold and every frame vector in both families is nonzero, including at indices in measure-zero sets. Show also that at least one frame pair and state realizing equality exist.

## Source or original work

    K. Mahesh Krishna, Quaternionic Buzano-Dragomir Inequality and Deutsch Entropic Uncertainty Principle, arXiv:2610.35881v1 (2026). §2, Question 2.12, p. 12, restricted to lower and simultaneous equality in equation (11), Theorem 2.9, p. 11. The frame and entropy definitions are on p. 10, and Definition 1.9 spans pp. 4–5.

## Definitions and assumptions

    Let $\mathcal Q$ be a right Hilbert space over the quaternions $\mathbb H$, complete in its inner-product norm. The inner product is right linear in the second variable. Let $(\Omega,\mu)$ and $(\Delta,\nu)$ be measure spaces and let $(\tau_\alpha)_{\alpha\in\Omega}$ and $(\omega_\beta)_{\beta\in\Delta}$ be continuous Parseval frames for $\mathcal Q$. For each $y\in\mathcal Q$, the coefficient maps are measurable and satisfy
    $$
    \int_\Omega |\langle\tau_\alpha,y\rangle|^2\,d\mu(\alpha)=\|y\|^2
    =\int_\Delta |\langle\omega_\beta,y\rangle|^2\,d\nu(\beta).
    $$
    Assume $\|\tau_\alpha\|\le 1$ for every $\alpha$ and $\|\omega_\beta\|\le 1$ for every $\beta$. A state $x$ is admissible if $x\ne 0$ and both $\langle\tau_\alpha,x\rangle\ne 0$ and $\langle\omega_\beta,x\rangle\ne 0$ hold at every index of the respective frames.
