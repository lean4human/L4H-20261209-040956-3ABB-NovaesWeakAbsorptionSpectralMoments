# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Novaes’s finite-channel weak-absorption spectral-moment conjecture

## Original statement

    Consider chaotic scattering with broken time-reversal symmetry and a fixed positive integer number $M$ of open channels, in perfectly coupled unitary-class random matrix theory. Measure times in units of the dwell time $\tau_d$. For $\gamma=\tau_d/\tau_a>0$, let $Q(\gamma)=(I_M-R)/\gamma$ be the time-delay matrix defined by the reflection matrix $R=SS^\dagger$ at the absorbing energy. Let $P_k(\gamma)=M^{-1}\langle\operatorname{Tr}(Q(\gamma)^k)\rangle$.
    
    Use the normalized inverse-delay-rate law of Grabsch. Write the inverse delay rates as $\gamma+x_i$ and use auxiliary coordinates $u_j\in[0,1]$. On $[0,\infty)^M\times[0,1]^M$, with $\Delta(z)=\prod_{i<j}(z_i-z_j)$, the weight and spectral moment are
    
    $$
    W_\gamma(x,u)=e^{-M(\sum_i x_i+\gamma\sum_j u_j)}\,\Delta(x)^2\Delta(u)^2
                  \prod_{i,j=1}^M(x_i+\gamma(1-u_j)),
    \qquad
    P_k(\gamma)=\frac{\displaystyle\int W_\gamma(x,u)\,
                 \frac1M\sum_{i=1}^M(x_i+\gamma)^{-k}\,dx\,du}
                       {\displaystyle\int W_\gamma(x,u)\,dx\,du}.
    $$
    
    At $\gamma=0$, the same rescaled weight gives the no-absorption law. Its $x$-marginal is proportional to $e^{-M\sum_i x_i}\Delta(x)^2\prod_i x_i^M$. Does Novaes’s Eq. (40) take the following form for every pair of positive integers $M,n$ with $n<M$?
    
    $$
    P_n(\gamma)=P_n(0)-\frac n2 P_{n+1}(0)\,\gamma+O(\gamma^2)
    \qquad(\gamma\downarrow0).
    $$
    
    The remainder is absolute and is bounded by $C\gamma^2$ for all sufficiently small positive $\gamma$, with constants allowed to depend on $M,n$.

## Source or original work

    Marcel Novaes, Time delay statistics for chaotic cavities with absorption, arXiv:2305.18235v1 [quant-ph] (2023), §4, Eq. (40), p. 6.

## Definitions and assumptions

    Perfect coupling, broken time-reversal symmetry ($\beta=2$), and dwell-time units. The positive integers $M,n$ satisfy $n<M$, which is exactly the range where the two zero-absorption moments $P_n(0)$ and $P_{n+1}(0)$ are both finite.
