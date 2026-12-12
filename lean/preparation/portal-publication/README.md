# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can every entanglement monotone be rescaled to give resource-independent entangling capacity?

## Original statement

    Let $E$ be a nonnegative real-valued entanglement monotone on the density matrices of all finite-dimensional bipartite systems. Do there always exist a strictly increasing function $g\colon[0,\infty)\to[0,\infty)$ with $g(0)=0$ and a rescaled entanglement monotone $F=g\circ E$ such that
    $$
    \mathcal C_F^{\mathcal D}(\Lambda)=\mathcal C_F(\Lambda)
    \qquad\text{for every finite-dimensional bipartite CPTP map }\Lambda?
    $$
    Here one function $g$ must work for every map and every system size. For $\Lambda$ acting on $a\otimes b$, extend it by the identity on the local ancillary systems $a'$ and $b'$ to obtain $\widetilde\Lambda$. With respect to the cut $aa'\mid bb'$, let $\mathcal S$ be the separable states and $\mathcal D$ all density matrices on the enlarged system. The two capacities are
    $$
    \begin{aligned}
    \mathcal C_F(\Lambda)&=\sup_{a',b',\,\sigma\in\mathcal S} F(\widetilde\Lambda(\sigma)),\\
    \mathcal C_F^{\mathcal D}(\Lambda)&=\sup_{a',b',\,\rho\in\mathcal D}
    \bigl(F(\widetilde\Lambda(\rho))-F(\rho)\bigr).
    \end{aligned}
    $$
    Both suprema allow all finite local ancillary dimensions and are taken in the extended real line.

## Source or original work

    Earl T. Campbell, Optimal Entangling Capacity of Dynamical Processes, Physical Review A 82, article 042314, 2010. Appendix B, page nine, final paragraph after Equation B Two, in the second arXiv version. Section One, page two, gives the capacity definitions.

## Definitions and assumptions

    A density matrix is positive semidefinite with trace one. Separable states are finite convex combinations of products of local density matrices. As in the use of monotonicity in Appendix A, a monotone vanishes on separable states and cannot increase under deterministic local operations and classical communication. The finite-dimensional formulation includes every finite-round protocol, with outcomes averaged into the final state. Every channel acts on the same principal bipartite system at input and output. One-dimensional ancillas represent the absence of an ancillary system. Additivity, subadditivity, continuity, and faithfulness are not required.

## Source attribution

Authors: Earl T. Campbell

Location: Appendix B, page nine, final paragraph after Equation B Two. The capacity definitions are in Section One, page two, Equations One and Two.

Earl T. Campbell posed the rescaling question. TrureTuring established the uniform gap for logarithmic negativity used in the counterexample argument.

Previous manuscript commit: `d385ae277c4d21a6c53c8780957db8b51fd6db3f`

## 中文题面

设 $E$ 是定义在所有有限维双体系统的密度矩阵上的非负实值纠缠单调量。是否总存在严格递增函数 $g\colon[0,\infty)\to[0,\infty)$，满足 $g(0)=0$，使重标定得到的 $F=g\circ E$ 仍是纠缠单调量，并且
$$
\mathcal C_F^{\mathcal D}(\Lambda)=\mathcal C_F(\Lambda)
\qquad\text{对每个有限维双体完全正保迹映射 }\Lambda\text{ 都成立}?
$$
同一个 $g$ 必须适用于所有映射和系统维数。对作用在 $a\otimes b$ 上的 $\Lambda$，在局部辅助系统 $a'$ 与 $b'$ 上张量恒等映射，得到扩张 $\widetilde\Lambda$。按 $aa'\mid bb'$ 划分，记扩张系统的可分态集合为 $\mathcal S$，全体密度矩阵为 $\mathcal D$。两种容量定义为
$$
\begin{aligned}
\mathcal C_F(\Lambda)&=\sup_{a',b',\,\sigma\in\mathcal S} F(\widetilde\Lambda(\sigma)),\\
\mathcal C_F^{\mathcal D}(\Lambda)&=\sup_{a',b',\,\rho\in\mathcal D}
\bigl(F(\widetilde\Lambda(\rho))-F(\rho)\bigr).
\end{aligned}
$$
两个上确界均遍历任意有限局部辅助维数，在扩展实数中取值。
