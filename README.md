# Optimal Halfspace Truncations, Symmetry Breaking, and Extremal Polyhedra Jammed in $k$ Disjoint Holes (MathOverflow 154900)

This repository contains a self-contained Lean 4 resolution of [MathOverflow question 154900](https://mathoverflow.net/questions/154900) (posed by Joseph O'Rourke on January 18, 2014, including Wlodek Kuperberg's affine-invariant variant), together with the companion 25-page AMS paper in [`paper/mathoverflow_154900.pdf`](paper/mathoverflow_154900.pdf) ([LaTeX source](paper/mathoverflow_154900.tex)).

## Mathematical summary

For a convex body $P \subset \mathbb{R}^n$ ($n \ge 2$) and $k \ge 2$, the $k$-hole jamming depth $d(P, k)$ is the supremum of all $d > 0$ for which there exist unit vectors $u_1, \ldots, u_k \in S^{n-1}$ with $d < w_P(u_i)$ whose open surface truncation caps $C_P(u_i, d) = \{x \in \partial P : \langle u_i, x \rangle > h_P(u_i) - d\}$ are pairwise disjoint, where $h_P(u) = \sup_{x \in P} \langle u, x \rangle$ and $w_P(u) = h_P(u) + h_P(-u)$. Write $d_n^*(k) = \sup_{P \in \mathcal{P}_n^1} d(P, k)$ over all full-dimensional convex polytopes in $\mathbb{R}^n$ of unit minimum circumradius.

Over `Mathlib.Analysis.Convex.Combination` and `Mathlib.Analysis.InnerProductSpace.PiL2`, we prove:

1. **General cap foundations, vertex threshold, and hypercube duality** (`surfaceCap_disjoint_iff_and_attainment`, `polytope_vertex_dichotomy_and_ball_pos`, `hypercube_cap_disjoint_iff`, `hypercube_four_cycle_and_exact_regimes`): Open boundary-cap and open solid-cap disjointness coincide, every $d(P, k) > 0$ is attained, $d(P, 2) = \mathrm{diam}(P)/2$, polytopes satisfy $d(P, k) > 0 \iff 1 \le k \le |V|$ whereas the unit ball $B^n$ satisfies the exact Tammes formula with $d(B^n, k) > 0$ for all $k \ge 1$, and on $C_n = [-1/\sqrt{n}, 1/\sqrt{n}]^n$ admissibility reduces to a concave 1D separation functional, giving $d(C_n, 2) = 1$, $d(C_n, 2^{n-1}) = 2/n$, $d(C_n, 2^n) = 1/n$ (each with uniqueness), and $d(C_n, k) = 0$ for $k > 2^n$.
2. **Complete spectrum and spontaneous symmetry breaking on the $3$-cube $C = C_3$** (`cube_three_and_four_eq_unique`, `cube_five_chiral_symmetry_breaking`, `cube_six_eq_unique`, `cube_seven_symmetry_breaking`, `cube_eight_and_beyond`): $d(C, 2) = 1$; $d(C, 3) = d(C, 4) = 2/3$ (uniquely corners of a parity tetrahedron); chiral $\mathbb{Z}_2 \to C_1$ breaking $d_{\mathrm{sym}} < 3507/(5000\sqrt{3}) < 439/(625\sqrt{3}) < d(C, 5) < 427/1000$; $d(C, 6) = 2/(3\sqrt{3})$ (uniquely the four rational equatorial $6$-cycles $(\pm 2/3, \pm 2/3, \mp 1/3)$); algebraic $S_3 \to \mathbb{Z}_2$ breaking $s_7 < 302029/(500000\sqrt{3}) < 302031/(500000\sqrt{3}) < d(C, 7) \le 2\sqrt{7}/15$ above the exact degree-12 $S_3$-optimum $P_7(s_7) = 0$; unique cuboctahedron corner rigidity $d(C, 8) = 1/3$; and $d(C, k) = 0$ for all $k \ge 9$.
3. **Regular simplices, extremal polyhedra, cross-polytope rigidity, asymptotics, and affine-invariant depth** (`regular_simplex_jammingDepth`, `extremal_polytope_exists`, `extremal_depth_spectrum_and_rigidity`, `extremal_depth_asymptotic_scaling`, `affine_jammingDepth_extremals`, `mathoverflow_154900`): $d(\Delta_n, k) = \frac{1}{2}\sqrt{(n+1)k/(n(k-1))}$ ($2 \le k \le n+1$); $d_n^*(k)$ equals the convex-body supremum and is always attained by a polytope with $\le k + 2(n-1)$ vertices; $d_n^*(k) = k/(2(k-1))$ for $2 \le k \le n+1$ (so $d_3^*(3) = 3/4$ on a triangular bipyramid and $d_3^*(4) = 2/3$ on the regular tetrahedron $T$ and cube $C$) and $d_n^*(k) = 1/2$ for $n+2 \le k \le 2n$ (with cross-polytope uniqueness at $k = 2n$), dropping strictly below $1/2 - \varepsilon_n$ for $k \ge 2n+1$ with $d_n^*(k) = \Theta_n(k^{-2/(n-1)})$ and $1/(8k) \le d_3^*(k) \le 108/k$. For the width-normalized functional $d_{\mathrm{aff}}(K, k)$, $d_{\mathrm{aff}}(K, n+1) = 1/2$ characterizes $n$-simplices and ellipsoids achieve the sharp minimum $d_{\mathrm{aff}}(K, 3) = 1/4$ among centrally symmetric convex bodies.

## Repository layout

- `Mathoverflow154900.lean` (8,886 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow154900`: 35 tactic-free public definitions, 15 exported theorems, 222 private helpers) over two Mathlib imports, using only `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` (448 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all fifteen theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_154900.tex`, `paper/mathoverflow_154900.pdf`: Companion 25-page AMS paper aligned with `Mathoverflow154900.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
