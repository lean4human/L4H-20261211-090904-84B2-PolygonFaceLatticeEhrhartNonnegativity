# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ehrhart Nonnegativity for Order Polytopes of Polygon Face Lattices

## Original statement

    For every integer $n\ge 3$, does the order polytope of the full face lattice of a convex $n$-gon have a nonnegative Ehrhart polynomial? Equivalently, writing $E_n(t)$ for its ordinary Ehrhart polynomial, is $[t^j]E_n(t)\ge 0$ for every $n\ge 3$ and every integer $j\ge 0$?

## Source or original work

    Teemu Lundström and Leonardo Saud Maia Leite, Order Polytopes of Crown Posets. Question Six dot Four on page twenty-two in arXiv version one and on printed page twenty-two in the journal. The same question appears as Question Six dot Five on page thirty-three in arXiv version five.

## Definitions and assumptions

    Let $P_n$ be a convex $n$-gon and let $\mathcal L(P_n)$ be its face lattice ordered by inclusion. It consists of the empty face, the $n$ vertices, the $n$ edges and the whole polygon. Number the vertices cyclically, with edge $i$ joining vertices $i$ and $i+1$ modulo $n$. The order polytope $\mathcal O(\mathcal L(P_n))$ consists of the coordinate vectors $x\in[0,1]^{\mathcal L(P_n)}$ satisfying $x_F\le x_G$ whenever $F\subseteq G$.
    
    For every integer $t\ge 0$, the ordinary Ehrhart polynomial satisfies
    $$
    E_n(t)=\bigl|t\mathcal O(\mathcal L(P_n))\cap\mathbb Z^{\mathcal L(P_n)}\bigr|
          =\Omega_{\mathcal L(P_n)}(t+1).
    $$
    Here $\Omega_Q(m)$ counts weakly order-preserving maps from $Q$ to $\{1,\ldots,m\}$. Equivalently, $E_n(t)$ counts weakly order-preserving labelings of all faces by $\{0,\ldots,t\}$.
