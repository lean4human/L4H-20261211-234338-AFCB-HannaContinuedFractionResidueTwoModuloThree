# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s residue-two classification for OEIS A338636

## Original statement

    Let $A(x)=\sum_{n\ge 0}a(n)x^n$ be the ordinary generating series defined below. Write $s_k$ for the $k$th term of the Stanley sequence $S(0,2)$, with $s_1=0$ and $s_2=2$. Hanna originally conjectured that for every positive integer $n$,
    $$
    a(n)\equiv 2\pmod{3}\quad\Longleftrightarrow\quad
    \exists\,k\in\mathbb{N}\;\bigl(k\ge 2\ \land\ n=s_k\bigr).
    $$

## Source or original work

    Paul D. Hanna, OEIS entry A338636, third item in the Formula section. The Name and Offset sections give the generating function and its indexing.

## Definitions and assumptions

    The series $A(x)\in\mathbb{Z}[[x]]$ has constant term one and satisfies the coefficientwise continued-fraction equation
    $$
    1=A(x)-\cfrac{x}{A(x)-\cfrac{3^2 x}{A(x)-\cfrac{5^2 x}{A(x)-\cfrac{7^2 x}{A(x)-\ddots}}}}.
    $$
    For $j\ge 1$ and $d\ge 0$, put
    $$
    T_{j,0}=A(x),\qquad
    T_{j,d+1}=A(x)-\frac{(2j+1)^2 x}{T_{j+1,d}}.
    $$
    At each depth $d$, the coefficients of $1$ and $A(x)-x/T_{1,d}$ agree through degree $d+1$. The constant term of every tail is one, so its inverse is defined in the ring of formal power series.
    
    The Stanley sequence starts with zero and two. At each step it appends the least integer greater than the last term that creates no three distinct terms in arithmetic progression.
