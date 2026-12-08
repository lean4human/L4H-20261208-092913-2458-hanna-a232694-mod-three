# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s divisibility-by-3 conjecture for OEIS A232694

## Original statement

    Show that a rational formal power series $A(x)\in\mathbb{Q}[[x]]$ exists with $A(0)=1$ and
    $$
    A'(x)=A\bigl(x(A'(x))^4\bigr).
    $$
    
    For every such series, show that $a(n)=n!\,[x^n]A(x)$ is an integer for every $n\geq 0$ and that $a(n)\equiv 0\pmod{3}$ for every $n\geq 3$.

## Source or original work

    Paul D. Hanna, The On-Line Encyclopedia of Integer Sequences, A232694 (2013), first conjecture in COMMENTS.

## Definitions and assumptions

    The indeterminate is $x$, and $[x^n]A(x)$ denotes the coefficient of $x^n$. The derivative and substitution are formal. The substitution is defined since $x(A'(x))^4$ has zero constant term. The sequence starts at $n=0$.
