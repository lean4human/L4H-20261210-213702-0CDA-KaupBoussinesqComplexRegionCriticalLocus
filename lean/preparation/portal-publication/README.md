# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kaup–Boussinesq critical points and values in the nonreal-root region

## Original statement

    For every polynomial $c$ satisfying the assumptions, determine all critical points of $\Phi|_U$, their differential ranks, and the value of $\Phi$ at each critical point.
    
    Give a necessary and sufficient condition for a phase point $(w,z,p_w,p_z)\in U$ to be critical. For arbitrary $(E,J)\in\mathbb R^2$, determine whether $(E,J)$ is a critical value of $\Phi|_U$ exactly when $P_{E,J}$ has a multiple nonreal root.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1 (2026). Section 4.4, Problem 22, p. 33, the singularities question.

## Definitions and assumptions

    Let $c\in\mathbb R[s]$ be an arbitrary monic polynomial of degree six with six distinct real roots. Set $m(s)=1$. Use the canonical coordinates $(w,z,p_w,p_z)$ on the real cotangent bundle $T^*\mathbb R^2$.
    
    Let $M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix}$ and define $g_1,g_2$ by $c(M)=g_1 M+g_2 I$. Equivalently, $g_1s+g_2$ is the remainder of $c(s)$ upon division by $s^2+ws+z$.
    
    Define the Hamiltonian $h$ and the commuting first integral $f$ by
    
    $$
    h=\tfrac12(2p_wp_z+wp_z^2)+g_1,\qquad f=\tfrac12(-p_w^2-2wp_wp_z+(z-w^2)p_z^2)-g_2.
    $$
    
    The momentum map is $\Phi=(h,f)$.
    
    The complex case is the open region $U=\{(w,z,p_w,p_z)\in T^*\mathbb R^2:w^2-4z<0\}$. The eigenvalues of $M$ there are $\lambda_\pm=(-w\pm i\sqrt{4z-w^2})/2$ and are conjugate. For a pair of levels $(E,J)\in\mathbb R^2$, let $P_{E,J}(s)=sE-J-c(s)$.
