module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Mathoverflow154900

/-- Euclidean `n`-space `R^n` equipped with the standard `L^2` inner product and norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Support height `h_P(u) = sup_{x in P} <u, x>` of a set `P` in direction `u`. -/
noncomputable def supportHeight {n : ℕ} (P : Set (Euc n)) (u : Euc n) : ℝ :=
  sSup ((fun x : Euc n => @inner ℝ (Euc n) _ u x) '' P)

/-- Directional width `w_P(u) = h_P(u) + h_P(-u)` between parallel supporting hyperplanes. -/
noncomputable def directionalWidth {n : ℕ} (P : Set (Euc n)) (u : Euc n) : ℝ :=
  supportHeight P u + supportHeight P (-u)

/-- Open solid truncation cap `{x in P | h_P(u) - d < <u, x>}` of depth `d` in direction `u`. -/
def solidCap {n : ℕ} (P : Set (Euc n)) (u : Euc n) (d : ℝ) : Set (Euc n) :=
  {x : Euc n | x ∈ P ∧ supportHeight P u - d < @inner ℝ (Euc n) _ u x}

/-- Open surface truncation disk `{x in frontier P | h_P(u) - d < <u, x>}` of depth `d`. -/
def surfaceCap {n : ℕ} (P : Set (Euc n)) (u : Euc n) (d : ℝ) : Set (Euc n) :=
  {x : Euc n | x ∈ frontier P ∧ supportHeight P u - d < @inner ℝ (Euc n) _ u x}

/-- Admissible `k`-hole configuration of depth `d`: unit outer normals `u_i`, proper cutting depth
`0 < d < w_P(u_i)`, and pairwise disjoint open surface truncation disks `surfaceCap P (u_i) d`. -/
def IsAdmissibleHoleConfig {n k : ℕ} (P : Set (Euc n)) (u : Fin k → Euc n) (d : ℝ) : Prop :=
  0 < d ∧
    (∀ i : Fin k, ‖u i‖ = 1 ∧ d < directionalWidth P (u i)) ∧
    Pairwise (fun i j : Fin k => Disjoint (surfaceCap P (u i) d) (surfaceCap P (u j) d))

/-- Optimal `k`-hole jamming depth `d(P, k)` (`0` when no positive depth is admissible). -/
noncomputable def jammingDepth {n : ℕ} (P : Set (Euc n)) (k : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ u : Fin k → Euc n, IsAdmissibleHoleConfig P u d}

/-- A `k`-tuple of unit directions attains the optimal positive jamming depth `d(P, k)`. -/
def IsOptimalHoleConfig {n k : ℕ} (P : Set (Euc n)) (u : Fin k → Euc n) : Prop :=
  IsAdmissibleHoleConfig P u (jammingDepth P k)

/-- A convex body in `R^n`: a compact convex subset with nonempty interior. -/
def IsConvexBody {n : ℕ} (P : Set (Euc n)) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- Full-dimensional convex polytope in `R^n`: finite convex hull with nonempty interior. -/
def IsConvexPolytope {n : ℕ} (P : Set (Euc n)) : Prop :=
  (∃ V : Finset (Euc n), P = convexHull ℝ (V : Set (Euc n))) ∧ (interior P).Nonempty

/-- `P` has a minimal circumscribed Euclidean ball of radius exactly `1`. -/
def HasMinCircumradiusOne {n : ℕ} (P : Set (Euc n)) : Prop :=
  (∃ c : Euc n, P ⊆ Metric.closedBall c 1) ∧
    ∀ (c : Euc n) (r : ℝ), P ⊆ Metric.closedBall c r → 1 ≤ r

/-- A compact convex body in `R^n` of minimal circumradius `1`. -/
def IsUnitCircumradiusBody {n : ℕ} (P : Set (Euc n)) : Prop :=
  IsConvexBody P ∧ HasMinCircumradiusOne P

/-- A full-dimensional convex polytope in `R^n` of minimal circumradius `1`. -/
def IsUnitCircumradiusPolytope {n : ℕ} (P : Set (Euc n)) : Prop :=
  IsConvexPolytope P ∧ HasMinCircumradiusOne P

/-- Extremal `k`-hole jamming depth `d_n^*(k)` over unit-circumradius polytopes in `R^n`. -/
noncomputable def extremalDepth (n k : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ P : Set (Euc n), IsUnitCircumradiusPolytope P ∧ d = jammingDepth P k}

/-- Extreme point of `P`: not a strict convex combination of distinct points of `P`. -/
def IsExtremePoint {n : ℕ} (P : Set (Euc n)) (v : Euc n) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ,
    0 < t → t < 1 → (1 - t) • x + t • y = v → x = v ∧ y = v

/-- The axis-aligned `n`-cube `C_n = [-1/sqrt(n), 1/sqrt(n)]^n` inscribed in the unit sphere. -/
def unitHypercube (n : ℕ) : Set (Euc n) :=
  {x : Euc n | ∀ r : Fin n, |x r| ≤ 1 / Real.sqrt (n : ℝ)}

/-- The axis-aligned 3-cube `C = [-1/sqrt(3), 1/sqrt(3)]^3` inscribed in the unit sphere. -/
abbrev unitCube : Set (Euc 3) := unitHypercube 3

/-- A sign vector in `{-1, 1}^n`. -/
def IsSignVector {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ r : Fin n, s r = 1 ∨ s r = -1

/-- Unit corner vector `(1/sqrt(n)) * s` in `R^n` associated with a sign vector `s`. -/
noncomputable def cornerNormal {n : ℕ} (s : Fin n → ℝ) : Euc n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r : Fin n => s r / Real.sqrt (n : ℝ))

/-- Predicate that `u` is one of the `2^n` unit corner normals `(+-1/sqrt n, ..., +-1/sqrt n)`. -/
def IsCornerNormal {n : ℕ} (u : Euc n) : Prop :=
  ∃ s : Fin n → ℝ, IsSignVector s ∧ u = cornerNormal s

/-- Predicate that `u` is a unit corner normal of prescribed sign parity `p in {-1, 1}`. -/
def IsParityCornerNormal {n : ℕ} (p : ℝ) (u : Euc n) : Prop :=
  ∃ s : Fin n → ℝ, IsSignVector s ∧ (∏ r : Fin n, s r) = p ∧ u = cornerNormal s

/-- Minimax pairwise separation `2 * sup_{t in [0,1]} sum_{u_r v_r < 0} min(t|u_r|, (1-t)|v_r|)`
governing disjointness of truncation caps on `unitHypercube n`. -/
noncomputable def cubePairSep {n : ℕ} (u v : Euc n) : ℝ :=
  2 * sSup ((fun t : ℝ =>
    ∑ r : Fin n,
      if u r * v r < 0 then min (t * |u r|) ((1 - t) * |v r|) else 0) '' Set.Icc 0 1)

/-- Action of a hyperoctahedral symmetry `(s, sigma)` in `{-1, 1}^n x S_n` on `R^n`. -/
def cubeSymm {n : ℕ} (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u : Euc n) : Euc n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r : Fin n => s r * u (σ r))

/-- Equatorial rational 6-cycle on `unitCube`: omitting `{s, -s}`, the six distinct unit vectors
with coordinates `+-2/3, +-2/3, -+1/3` on the remaining six sign orthants. -/
def IsEquatorialSixCycle (u : Fin 6 → Euc 3) : Prop :=
  ∃ s : Fin 3 → ℝ, IsSignVector s ∧ Function.Injective u ∧
    ∀ i : Fin 6, ∃ (p : ℝ) (r₀ : Fin 3), (p = 1 ∨ p = -1) ∧
      u i r₀ = -(p * s r₀) * (1 / 3) ∧
      ∀ r : Fin 3, r ≠ r₀ → u i r = p * s r * (2 / 3)

/-- `Z_2`-symmetric 5-hole configuration on an induced `P_5` of `unitCube` (up to `B_3` and
relabeling), with canonical signs invariant under `(x, y, z) |-> (y, x, z)`. -/
def IsZ2SymmetricP5Config (u : Fin 5 → Euc 3) : Prop :=
  (∀ i : Fin 5, ‖u i‖ = 1) ∧
    ∃ (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (pm : Equiv.Perm (Fin 5)),
      IsSignVector s ∧
      (let w : Fin 5 → Euc 3 := fun i => cubeSymm s σ (u (pm i))
       w 0 0 ≤ 0 ∧ 0 ≤ w 0 1 ∧ 0 ≤ w 0 2 ∧
       w 1 0 ≤ 0 ∧ 0 ≤ w 1 1 ∧ w 1 2 ≤ 0 ∧
       w 2 0 ≤ 0 ∧ w 2 1 ≤ 0 ∧ w 2 2 ≤ 0 ∧
       w 4 0 = w 0 1 ∧ w 4 1 = w 0 0 ∧ w 4 2 = w 0 2 ∧
       w 3 0 = w 1 1 ∧ w 3 1 = w 1 0 ∧ w 3 2 = w 1 2 ∧
       w 2 1 = w 2 0)

/-- `S_3`-symmetric 7-hole configuration on a punctured 3-cube (up to `B_3` and relabeling),
omitting `(+,+,+)` and invariant under coordinate permutations in `S_3`. -/
def IsS3SymmetricK7Config (u : Fin 7 → Euc 3) : Prop :=
  (∀ i : Fin 7, ‖u i‖ = 1) ∧
    ∃ (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (pm : Equiv.Perm (Fin 7))
      (x₀ a b c d : ℝ),
      IsSignVector s ∧ 0 ≤ x₀ ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      (let w : Fin 7 → Euc 3 := fun i => cubeSymm s σ (u (pm i))
       w 0 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-x₀, -x₀, -x₀] ∧
       w 1 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![b, -a, -a] ∧
       w 2 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-a, b, -a] ∧
       w 3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-a, -a, b] ∧
       w 4 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-c, d, d] ∧
       w 5 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![d, -c, d] ∧
       w 6 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![d, d, -c])

/-- Degree-12 integer polynomial for the optimal `S_3`-symmetric 7-hole depth on `unitCube`. -/
def cubeSevenSymPoly (s : ℝ) : ℝ :=
  1024 - 6144 * s + 4608 * s ^ 2 + 36864 * s ^ 3 - 84672 * s ^ 4 + 31104 * s ^ 5 +
    70848 * s ^ 6 - 67392 * s ^ 7 + 19440 * s ^ 9 + 5832 * s ^ 10 - 17496 * s ^ 11 +
    6561 * s ^ 12

/-- A regular `n`-simplex inscribed in the unit sphere of `R^n` (centered at the origin). -/
def IsRegularUnitSimplex {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ v : Fin (n + 1) → Euc n,
    (∀ i : Fin (n + 1), ‖v i‖ = 1) ∧
    (∀ i j : Fin (n + 1), i ≠ j → @inner ℝ (Euc n) _ (v i) (v j) = -(1 / (n : ℝ))) ∧
    P = convexHull ℝ (Set.range v)

/-- Regular unit-circumradius tetrahedron in `R^3` (even-parity vertices of `unitCube`). -/
noncomputable def regularTetrahedron : Set (Euc 3) :=
  convexHull ℝ (Set.range fun i : Fin 4 =>
    cornerNormal (match i with
      | 0 => ![1, 1, 1]
      | 1 => ![1, -1, -1]
      | 2 => ![-1, 1, -1]
      | 3 => ![-1, -1, 1]))

/-- Standard regular unit cross-polytope `conv(+-e_1, ..., +-e_n)` in `R^n`. -/
noncomputable def standardCrossPolytope (n : ℕ) : Set (Euc n) :=
  convexHull ℝ {x : Euc n |
    ∃ r : Fin n, x = EuclideanSpace.single r (1 : ℝ) ∨ x = -EuclideanSpace.single r (1 : ℝ)}

/-- A unit-circumradius congruent copy of the regular cross-polytope in `R^n`. -/
def IsRegularUnitCrossPolytope {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ (c : Euc n) (e : Fin n → Euc n),
    Orthonormal ℝ e ∧
    P = convexHull ℝ {x : Euc n | ∃ r : Fin n, x = c + e r ∨ x = c - e r}

/-- Unit-circumradius equilateral triangular bipyramid in `R^3` with poles `(0, 0, +-1)`. -/
noncomputable def unitTriangularBipyramid : Set (Euc 3) :=
  convexHull ℝ (Set.range fun i : Fin 5 =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (match i with
      | 0 => ![1, 0, 0]
      | 1 => ![-1 / 2, Real.sqrt 3 / 2, 0]
      | 2 => ![-1 / 2, -(Real.sqrt 3 / 2), 0]
      | 3 => ![0, 0, 1]
      | 4 => ![0, 0, -1]))

/-- An `n`-simplex in `R^n`: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ v : Fin (n + 1) → Euc n, AffineIndependent ℝ v ∧ P = convexHull ℝ (Set.range v)

/-- Central symmetry of a subset of `R^n` about some point `c`. -/
def IsCentrallySymmetric {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ c : Euc n, ∀ x : Euc n, c + x ∈ P ↔ c - x ∈ P

/-- Affine-invariant `k`-hole depth `d_aff(P, k)` with cap depths `r * w_P(u_i)`, `r in (0, 1)`. -/
noncomputable def affineJammingDepth {n : ℕ} (P : Set (Euc n)) (k : ℕ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ u : Fin k → Euc n,
    (∀ i : Fin k, ‖u i‖ = 1) ∧
    Pairwise (fun i j : Fin k =>
      Disjoint (surfaceCap P (u i) (r * directionalWidth P (u i)))
        (surfaceCap P (u j) (r * directionalWidth P (u j))))}

/-! ### Section 1: General Convex-Body Foundations, Vertex Dichotomy, and Ball Formula -/

open Real
open scoped RealInnerProductSpace
open Finset Submodule Metric Filter

theorem surfaceCap_disjoint_iff_and_attainment {n : ℕ} (hn : 2 ≤ n) {P : Set (Euc n)}
    (hB : IsConvexBody P) :
    (∀ (u₁ u₂ : Euc n) (d₁ d₂ : ℝ), ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      (Disjoint (surfaceCap P u₁ d₁) (surfaceCap P u₂ d₂) ↔
        Disjoint (solidCap P u₁ d₁) (solidCap P u₂ d₂))) ∧
    (∀ (k : ℕ) (u : Fin k → Euc n) (d : ℝ), 2 ≤ k →
      (IsAdmissibleHoleConfig P u d ↔
        0 < d ∧ (∀ i : Fin k, ‖u i‖ = 1) ∧
          Pairwise (fun i j : Fin k => Disjoint (solidCap P (u i) d) (solidCap P (u j) d)))) ∧
    (∀ k : ℕ, 2 ≤ k → 0 < jammingDepth P k → ∃ u : Fin k → Euc n, IsOptimalHoleConfig P u) ∧
    (∀ k : ℕ, 1 ≤ k → jammingDepth P (k + 1) ≤ jammingDepth P k) ∧
    jammingDepth P 2 = Metric.diam P / 2 := by
  sorry

theorem polytope_vertex_dichotomy_and_ball_pos {n : ℕ} (hn : 2 ≤ n) :
    (∀ V : Finset (Euc n),
      (interior (convexHull ℝ (V : Set (Euc n)))).Nonempty →
      (∀ v ∈ V, IsExtremePoint (convexHull ℝ (V : Set (Euc n))) v) →
      (∀ k : ℕ, 1 ≤ k →
        (0 < jammingDepth (convexHull ℝ (V : Set (Euc n))) k ↔ k ≤ V.card)) ∧
      (∀ k : ℕ, V.card < k → jammingDepth (convexHull ℝ (V : Set (Euc n))) k = 0)) ∧
    IsUnitCircumradiusBody (Metric.closedBall (0 : Euc n) 1) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < jammingDepth (Metric.closedBall (0 : Euc n) 1) k) ∧
    (∀ (k : ℕ) (u : Fin k → Euc n) (d : ℝ), 2 ≤ k → d ≤ 1 →
      (IsAdmissibleHoleConfig (Metric.closedBall (0 : Euc n) 1) u d ↔
        0 < d ∧ (∀ i : Fin k, ‖u i‖ = 1) ∧
          ∀ i j : Fin k, i ≠ j → d ≤ 1 - Real.sqrt ((1 + ⟪u i, u j⟫) / 2))) := by
  sorry

theorem hypercube_cap_disjoint_iff {n : ℕ} (hn : 2 ≤ n) :
    IsUnitCircumradiusPolytope (unitHypercube n) ∧
    ∀ (u v : Euc n) (d : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → 0 < d →
      (Disjoint (surfaceCap (unitHypercube n) u d) (surfaceCap (unitHypercube n) v d) ↔
        Real.sqrt (n : ℝ) * d ≤ cubePairSep u v) := by
  sorry

theorem hypercube_four_cycle_and_exact_regimes {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 2 ^ (n - 2) < k →
      jammingDepth (unitHypercube n) k ≤
        Real.sqrt (2 * (k : ℝ) / ((k : ℝ) - (2 : ℝ) ^ (n - 2))) / (n : ℝ)) ∧
    (∀ k : ℕ, 5 * 2 ^ (n - 2) < 3 * k →
      jammingDepth (unitHypercube n) k ≤
        Real.sqrt (2 * (k : ℝ) / (3 * (k : ℝ) - 5 * (2 : ℝ) ^ (n - 2))) / (n : ℝ)) ∧
    (∀ k : ℕ, 2 ^ (n - 1) < k →
      jammingDepth (unitHypercube n) k ≤
        Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) - (2 : ℝ) ^ (n - 1)))) / (n : ℝ)) ∧
    jammingDepth (unitHypercube n) 2 = 1 ∧
    (∀ u : Fin 2 → Euc n,
      IsOptimalHoleConfig (unitHypercube n) u ↔ IsCornerNormal (u 0) ∧ u 1 = -u 0) ∧
    jammingDepth (unitHypercube n) (2 ^ (n - 1)) = 2 / (n : ℝ) ∧
    (∀ u : Fin (2 ^ (n - 1)) → Euc n,
      IsOptimalHoleConfig (unitHypercube n) u ↔
        Function.Injective u ∧
          ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i, IsParityCornerNormal p (u i)) ∧
    jammingDepth (unitHypercube n) (2 ^ (n - 1) + 1) < 2 / (n : ℝ) ∧
    jammingDepth (unitHypercube n) (2 ^ n) = 1 / (n : ℝ) ∧
    (∀ u : Fin (2 ^ n) → Euc n,
      IsOptimalHoleConfig (unitHypercube n) u ↔
        Function.Injective u ∧ ∀ i, IsCornerNormal (u i)) ∧
    (∀ k : ℕ, 1 ≤ k → (0 < jammingDepth (unitHypercube n) k ↔ k ≤ 2 ^ n)) ∧
    (∀ k : ℕ, 2 ^ n < k → jammingDepth (unitHypercube n) k = 0) := by
  sorry

theorem cube_three_and_four_eq_unique :
    jammingDepth unitCube 3 = 2 / 3 ∧
    jammingDepth unitCube 4 = 2 / 3 ∧
    (∀ u : Fin 3 → Euc 3,
      IsOptimalHoleConfig unitCube u ↔
        Function.Injective u ∧
          ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i : Fin 3, IsParityCornerNormal p (u i)) ∧
    (∀ u : Fin 4 → Euc 3,
      IsOptimalHoleConfig unitCube u ↔
        Function.Injective u ∧
          ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i : Fin 4, IsParityCornerNormal p (u i)) := by
  sorry

theorem cube_five_chiral_symmetry_breaking :
    439 / (625 * Real.sqrt 3) < jammingDepth unitCube 5 ∧
    jammingDepth unitCube 5 < 427 / 1000 ∧
    3507 / (5000 * Real.sqrt 3) < 439 / (625 * Real.sqrt 3) ∧
    (∀ (u : Fin 5 → Euc 3) (d : ℝ),
      IsZ2SymmetricP5Config u → IsAdmissibleHoleConfig unitCube u d →
      d < 3507 / (5000 * Real.sqrt 3)) ∧
    (∀ u : Fin 5 → Euc 3, IsZ2SymmetricP5Config u → ¬IsOptimalHoleConfig unitCube u) := by
  sorry

theorem cube_six_eq_unique :
    jammingDepth unitCube 6 = 2 / (3 * Real.sqrt 3) ∧
    ∀ u : Fin 6 → Euc 3, IsOptimalHoleConfig unitCube u ↔ IsEquatorialSixCycle u := by
  sorry

theorem cube_seven_symmetry_breaking :
    (∃ s₇ : ℝ,
      302027 / (500000 * Real.sqrt 3) < s₇ ∧
      s₇ < 302029 / (500000 * Real.sqrt 3) ∧
      cubeSevenSymPoly s₇ = 0 ∧
      (∃ u : Fin 7 → Euc 3, IsS3SymmetricK7Config u ∧ IsAdmissibleHoleConfig unitCube u s₇) ∧
      (∀ (u : Fin 7 → Euc 3) (d : ℝ),
        IsS3SymmetricK7Config u → IsAdmissibleHoleConfig unitCube u d → d ≤ s₇)) ∧
    302029 / (500000 * Real.sqrt 3) < 302031 / (500000 * Real.sqrt 3) ∧
    302031 / (500000 * Real.sqrt 3) < jammingDepth unitCube 7 ∧
    jammingDepth unitCube 7 ≤ 2 * Real.sqrt 7 / 15 ∧
    (∀ u : Fin 7 → Euc 3, IsS3SymmetricK7Config u → ¬IsOptimalHoleConfig unitCube u) := by
  sorry

theorem cube_eight_and_beyond :
    jammingDepth unitCube 8 = 1 / 3 ∧
    (1 / 3 : ℝ) ≠ 2 / (3 * Real.sqrt 3) ∧
    (∀ u : Fin 8 → Euc 3,
      IsOptimalHoleConfig unitCube u ↔
        Function.Injective u ∧ ∀ i : Fin 8, IsCornerNormal (u i)) ∧
    (∀ k : ℕ, 9 ≤ k → jammingDepth unitCube k = 0) := by
  sorry

theorem regular_simplex_jammingDepth :
    (∀ (n : ℕ), 2 ≤ n → ∀ P : Set (Euc n), IsRegularUnitSimplex P →
      IsUnitCircumradiusPolytope P ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
        jammingDepth P k =
          Real.sqrt (((n + 1 : ℝ) * (k : ℝ)) / ((n : ℝ) * ((k : ℝ) - 1))) / 2) ∧
      (∀ k : ℕ, n + 1 < k → jammingDepth P k = 0)) ∧
    IsRegularUnitSimplex regularTetrahedron ∧
    IsUnitCircumradiusPolytope regularTetrahedron ∧
    jammingDepth regularTetrahedron 2 = Real.sqrt 6 / 3 ∧
    jammingDepth regularTetrahedron 3 = Real.sqrt 2 / 2 ∧
    jammingDepth regularTetrahedron 4 = 2 / 3 ∧
    (∀ k : ℕ, 5 ≤ k → jammingDepth regularTetrahedron k = 0) := by
  sorry

theorem extremal_polytope_exists {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    0 < extremalDepth n k ∧
    extremalDepth n k ≤ 1 ∧
    (∃ (P : Set (Euc n)) (V : Finset (Euc n)),
      V.card ≤ k + 2 * (n - 1) ∧
      P = convexHull ℝ (V : Set (Euc n)) ∧
      IsUnitCircumradiusPolytope P ∧
      jammingDepth P k = extremalDepth n k ∧
      ∀ K : Set (Euc n), IsUnitCircumradiusBody K → jammingDepth K k ≤ jammingDepth P k) ∧
    (∀ Q : Set (Euc n), IsUnitCircumradiusPolytope Q → jammingDepth Q k ≤ extremalDepth n k) := by
  sorry

theorem extremal_depth_spectrum_and_rigidity {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
      extremalDepth n k = (k : ℝ) / (2 * ((k : ℝ) - 1))) ∧
    (∀ (P : Set (Euc n)) (V : Finset (Euc n)),
      IsUnitCircumradiusPolytope P → P = convexHull ℝ (V : Set (Euc n)) → V.card = n + 1 →
      jammingDepth P (n + 1) = ((n : ℝ) + 1) / (2 * (n : ℝ)) →
      ∃ c : Euc n, IsRegularUnitSimplex ((fun x => x - c) '' P)) ∧
    IsUnitCircumradiusPolytope (standardCrossPolytope n) ∧
    jammingDepth (standardCrossPolytope n) (2 * n) = 1 / 2 ∧
    (∀ k : ℕ, n + 2 ≤ k → k ≤ 2 * n → extremalDepth n k = 1 / 2) ∧
    (∀ (P : Set (Euc n)) (V : Finset (Euc n)),
      IsUnitCircumradiusPolytope P → P = convexHull ℝ (V : Set (Euc n)) → V.card = 2 * n →
      jammingDepth P (2 * n) = 1 / 2 → IsRegularUnitCrossPolytope P) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 2 * n + 1 ≤ k → extremalDepth n k ≤ 1 / 2 - ε) ∧
    IsUnitCircumradiusPolytope unitTriangularBipyramid ∧
    jammingDepth unitTriangularBipyramid 3 = 3 / 4 ∧
    jammingDepth regularTetrahedron 4 = 2 / 3 ∧
    jammingDepth unitCube 4 = 2 / 3 := by
  sorry

theorem extremal_depth_asymptotic_scaling :
    (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) ≤ (4 * ((n : ℝ) - 1)) ^ (n - 1) * (k : ℝ) ^ 2 * (extremalDepth n k) ^ (n - 1) ∧
      (k : ℝ) ^ 2 * (extremalDepth n k) ^ (n - 1) ≤
        (2 * (n : ℝ)) ^ 2 * ((9 : ℝ) * (n : ℝ) ^ 2 / 2) ^ (n - 1)) ∧
    (∀ k : ℕ, 2 ≤ k →
      1 / (8 * (k : ℝ)) ≤ extremalDepth 3 k ∧ extremalDepth 3 k ≤ 108 / (k : ℝ)) := by
  sorry

theorem affine_jammingDepth_extremals :
    (∀ (n : ℕ), 2 ≤ n →
      (∀ (K : Set (Euc n)) (A : Euc n ≃ᵃ[ℝ] Euc n) (k : ℕ),
        IsConvexBody K → affineJammingDepth (A '' K) k = affineJammingDepth K k) ∧
      (∀ (K : Set (Euc n)) (k : ℕ), IsConvexBody K → 2 ≤ k →
        0 ≤ affineJammingDepth K k ∧ affineJammingDepth K k ≤ 1 / 2) ∧
      (∀ K : Set (Euc n), IsConvexBody K →
        (affineJammingDepth K (n + 1) = 1 / 2 ↔ IsSimplex K)) ∧
      (∀ A : Euc n ≃ᵃ[ℝ] Euc n,
        affineJammingDepth (A '' Metric.closedBall (0 : Euc n) 1) 3 = 1 / 4) ∧
      (∀ K : Set (Euc n), IsConvexBody K → IsCentrallySymmetric K →
        1 / 4 ≤ affineJammingDepth K 3)) ∧
    affineJammingDepth regularTetrahedron 4 = 1 / 2 ∧
    affineJammingDepth (Metric.closedBall (0 : Euc 3) 1) 4 = (3 - sqrt 3) / 6 := by
  sorry

theorem mathoverflow_154900 :
    (IsUnitCircumradiusPolytope unitCube ∧
      jammingDepth unitCube 2 = 1 ∧
      jammingDepth unitCube 3 = 2 / 3 ∧
      jammingDepth unitCube 4 = 2 / 3 ∧
      (439 / (625 * sqrt 3) < jammingDepth unitCube 5 ∧
        jammingDepth unitCube 5 < 427 / 1000 ∧
        ∀ (u : Fin 5 → Euc 3) (d : ℝ),
          IsZ2SymmetricP5Config u → IsAdmissibleHoleConfig unitCube u d →
          d < 3507 / (5000 * sqrt 3)) ∧
      (jammingDepth unitCube 6 = 2 / (3 * sqrt 3) ∧
        ∀ u : Fin 6 → Euc 3, IsOptimalHoleConfig unitCube u ↔ IsEquatorialSixCycle u) ∧
      (302031 / (500000 * sqrt 3) < jammingDepth unitCube 7 ∧
        jammingDepth unitCube 7 ≤ 2 * sqrt 7 / 15 ∧
        ∃ s₇ : ℝ, cubeSevenSymPoly s₇ = 0 ∧ s₇ < 302029 / (500000 * sqrt 3) ∧
          (∃ u : Fin 7 → Euc 3, IsS3SymmetricK7Config u ∧ IsAdmissibleHoleConfig unitCube u s₇) ∧
          ∀ (u : Fin 7 → Euc 3) (d : ℝ),
            IsS3SymmetricK7Config u → IsAdmissibleHoleConfig unitCube u d → d ≤ s₇) ∧
      (jammingDepth unitCube 8 = 1 / 3 ∧
        (∀ u : Fin 8 → Euc 3,
          IsOptimalHoleConfig unitCube u ↔ Function.Injective u ∧ ∀ i, IsCornerNormal (u i)) ∧
        ∀ k : ℕ, 9 ≤ k → jammingDepth unitCube k = 0)) ∧
    ((∀ k : ℕ, 2 ≤ k → ∃ P : Set (Euc 3), IsUnitCircumradiusPolytope P ∧
        jammingDepth P k = extremalDepth 3 k ∧
        ∀ Q : Set (Euc 3), IsUnitCircumradiusBody Q → jammingDepth Q k ≤ jammingDepth P k) ∧
      extremalDepth 3 2 = 1 ∧
      extremalDepth 3 3 = 3 / 4 ∧
      jammingDepth unitTriangularBipyramid 3 = 3 / 4 ∧
      extremalDepth 3 4 = 2 / 3 ∧
      IsUnitCircumradiusPolytope regularTetrahedron ∧
      jammingDepth regularTetrahedron 4 = 2 / 3 ∧
      (∀ Q : Set (Euc 3), IsUnitCircumradiusPolytope Q →
        jammingDepth Q 4 ≤ jammingDepth regularTetrahedron 4) ∧
      extremalDepth 3 5 = 1 / 2 ∧
      extremalDepth 3 6 = 1 / 2 ∧
      IsUnitCircumradiusPolytope (standardCrossPolytope 3) ∧
      jammingDepth (standardCrossPolytope 3) 6 = 1 / 2 ∧
      (∀ (P : Set (Euc 3)) (V : Finset (Euc 3)), IsUnitCircumradiusPolytope P →
        P = convexHull ℝ (V : Set (Euc 3)) → V.card = 6 →
        jammingDepth P 6 = 1 / 2 → IsRegularUnitCrossPolytope P) ∧
      (∀ k : ℕ, 7 ≤ k → extremalDepth 3 k < 1 / 2) ∧
      (∀ k : ℕ, 2 ≤ k →
        1 / (8 * (k : ℝ)) ≤ extremalDepth 3 k ∧ extremalDepth 3 k ≤ 108 / (k : ℝ))) ∧
    ((∀ K : Set (Euc 3), IsConvexBody K → (affineJammingDepth K 4 = 1 / 2 ↔ IsSimplex K)) ∧
      affineJammingDepth (Metric.closedBall (0 : Euc 3) 1) 3 = 1 / 4 ∧
      ∀ K : Set (Euc 3), IsConvexBody K → IsCentrallySymmetric K →
        1 / 4 ≤ affineJammingDepth K 3) := by
  sorry

end Mathoverflow154900

end
