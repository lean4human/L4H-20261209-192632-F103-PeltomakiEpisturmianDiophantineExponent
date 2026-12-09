# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finiteness of the Diophantine exponent of aperiodic episturmian words (Peltomäki’s Conjecture 8.4)

## Original statement

    Let $A$ be a finite alphabet and let $\Delta=y_1y_2\cdots$ be an infinite word over $A$. Write $w^{(+)}$ for the shortest palindrome having $w$ as a prefix. Starting from $u_1=\varepsilon$, put $u_{k+1}=(u_k y_k)^{(+)}$. The words $u_k$ converge to the standard episturmian word $c_\Delta$. A one-sided infinite word $t$ over $A$ is episturmian with directive word $\Delta$ if $t$ and $c_\Delta$ have the same finite contiguous factors, and it is aperiodic if it is not ultimately periodic.
    
    For an aperiodic episturmian word, write $\Delta=x_1^{a_1}x_2^{a_2}\cdots$ in maximal constant runs, with $a_k\ge 1$ and $x_k\ne x_{k+1}$. The partial quotients of $t$ are the run lengths $a_k$.
    
    The Diophantine exponent $\operatorname{dio}(t)$ is the supremum, allowing $+\infty$, of the real numbers $\rho$ for which $t$ has arbitrarily long prefixes of the form $UV^e$ satisfying
    $$\frac{|UV^e|}{|U|+|V|}\ge \rho.$$
    Here $U$ and $V$ are finite words, $V\ne\varepsilon$, and the fractional power $V^e$ is a finite prefix of $VV\cdots$ of length $e|V|$, with $e\ge 1$.
    
    Does the following equivalence hold for every aperiodic episturmian word $t$?
    $$\operatorname{dio}(t)<+\infty\quad\Longleftrightarrow\quad (a_k)_{k\ge 1}\text{ is bounded}$$

## Source or original work

    Jarkko Peltomäki, “Initial nonrepetitive complexity of regular episturmian words and their Diophantine exponents,” European Journal of Combinatorics 118 (2024), 103942. DOI 10.1016/j.ejc.2024.103942. arXiv:2103.08351v3 (28 February 2024). arXiv:2103.08351v3, §8, Conjecture 8.4, p. 46. See Definition 1.1 (p. 3), §2 (p. 4), and §3–3.1 and equation (2) (pp. 4–5). Theorem 6.6 (p. 32) treats the regular case.

## Definitions and assumptions

    The alphabet is finite. The word is one-sided and aperiodic. Equation (2) uses maximal runs of the directive word. Boundedness means a single bound for all run lengths.
