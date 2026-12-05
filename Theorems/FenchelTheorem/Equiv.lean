import Theorems.FenchelTheorem.A
import Theorems.FenchelTheorem.B

/-!
# Fenchel's theorem: statements A and B are equivalent (Euler)

The two statements are matched, never proved: curve by curve, `A` (curves in
`EuclideanSpace ℝ (Fin 3)`, curvature `‖T'‖/‖γ'‖`, plane = affine subspace of dimension 2) is
translated to `B` (curves in `Fin 3 → ℝ`, curvature `|γ'×γ''|/|γ'|³`, plane = `p + a u + b v`).
The total curvatures agree integrand by integrand (Lagrange's identity), and the two notions of
convex plane curve agree via an affine parametrisation of the plane.
-/

open scoped ContDiff
open Real
namespace TuriMath.FenchelTheorem.Equiv

abbrev E3 := A.E3

noncomputable abbrev eqv : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

/-- coordinates of a curve -/
noncomputable def co (γ : ℝ → E3) : ℝ → Fin 3 → ℝ := fun t => WithLp.ofLp (γ t)

lemma deriv_co {γ : ℝ → E3} (h : Differentiable ℝ γ) (t : ℝ) :
    deriv (co γ) t = WithLp.ofLp (deriv γ t) := by
  have := eqv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h t).hasDerivAt
  exact this.deriv

lemma contDiff_co {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (co γ) :=
  eqv.contDiff.comp h

lemma contDiff_co_iff (γ : ℝ → E3) : ContDiff ℝ ∞ (co γ) ↔ ContDiff ℝ ∞ γ :=
  ⟨fun h => by simpa [co, Function.comp_def] using eqv.symm.contDiff.comp h, contDiff_co⟩

lemma deriv_co_fun {γ : ℝ → E3} (h : Differentiable ℝ γ) :
    deriv (co γ) = co (deriv γ) := funext (deriv_co h)

lemma deriv_ne_zero_iff {γ : ℝ → E3} (h : Differentiable ℝ γ) (t : ℝ) :
    deriv (co γ) t ≠ 0 ↔ deriv γ t ≠ 0 := by
  rw [deriv_co h]; simp

lemma periodic_co (γ : ℝ → E3) (L : ℝ) : Function.Periodic (co γ) L ↔ Function.Periodic γ L := by
  constructor
  · intro h t; exact WithLp.ofLp_injective 2 (h t)
  · intro h t; simp [co, h t]

/-- Lagrange's identity -/
lemma lagrange (u v : E3) :
    (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) ⬝ᵥ (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))
      = ‖u‖^2 * ‖v‖^2 - (inner ℝ u v)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, cross_apply,
    dotProduct]
  simp
  ring

lemma differentiable_deriv_of {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) : Differentiable ℝ (deriv γ) := by
  have := h.iterate_deriv 1
  simpa using this.differentiable (by simp)

lemma differentiable_of {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) : Differentiable ℝ γ :=
  h.differentiable (by simp)

lemma hasDerivAt_unitTangent {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) (t : ℝ) (ht : deriv γ t ≠ 0) :
    HasDerivAt (A.unitTangent γ)
      (‖deriv γ t‖⁻¹ • deriv (deriv γ) t +
        (-(inner ℝ (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖) / (‖deriv γ t‖)^2) • deriv γ t) t := by
  have hd : HasDerivAt (deriv γ) (deriv (deriv γ) t) t := (differentiable_deriv_of h t).hasDerivAt
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have h1 := hd.norm_sq
  have h2 : HasDerivAt (fun s => ‖deriv γ s‖)
      (2 * inner ℝ (deriv γ t) (deriv (deriv γ) t) / (2 * Real.sqrt (‖deriv γ t‖^2))) t := by
    have := h1.sqrt (pow_ne_zero 2 hn0)
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have h2' : HasDerivAt (fun s => ‖deriv γ s‖)
      (inner ℝ (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖) t := by
    convert h2 using 1
    rw [Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have h3 := (h2'.inv hn0).smul hd
  have e : A.unitTangent γ = (fun s => ‖deriv γ s‖)⁻¹ • deriv γ := by funext s; rfl
  rw [e]; exact h3

lemma norm_sq_T' (v w : E3) (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • w + (-(inner ℝ v w / ‖v‖) / ‖v‖^2) • v‖^2
      = (‖v‖^2 * ‖w‖^2 - (inner ℝ v w)^2) / (‖v‖^2)^2 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, real_inner_comm w v]
  simp only [norm_inv, norm_norm, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, conj_trivial]
  field_simp
  ring

lemma integrand_eq {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) (hr : ∀ t, deriv γ t ≠ 0) (t : ℝ) :
    A.curvature γ t * ‖deriv γ t‖ =
      B.len (crossProduct (deriv (co γ) t) (deriv (deriv (co γ)) t)) /
        (deriv (co γ) t ⬝ᵥ deriv (co γ) t) := by
  have hd := differentiable_of h
  have hdd := differentiable_deriv_of h
  rw [deriv_co_fun hd, deriv_co_fun hdd]
  set v := deriv γ t with hv
  set w := deriv (deriv γ) t with hw
  have hv0 : v ≠ 0 := hr t
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have hn2 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  unfold A.curvature
  rw [div_mul_cancel₀ _ hn, (hasDerivAt_unitTangent h t hv0).deriv]
  have hdot : (co (deriv γ) t ⬝ᵥ co (deriv γ) t) = ‖v‖^2 := by
    rw [hv, EuclideanSpace.norm_sq_eq]
    simp [co, dotProduct, sq]
  have hcross : crossProduct (co (deriv γ) t) (co (deriv (deriv γ)) t) ⬝ᵥ
      crossProduct (co (deriv γ) t) (co (deriv (deriv γ)) t) = ‖v‖^2 * ‖w‖^2 - (inner ℝ v w)^2 :=
    lagrange v w
  unfold B.len
  rw [hdot, hcross]
  have hT := norm_sq_T' v w hv0
  have hnn : 0 ≤ ‖v‖^2 * ‖w‖^2 - (inner ℝ v w)^2 := by
    have : 0 ≤ ‖‖v‖⁻¹ • w + (-(inner ℝ v w / ‖v‖) / ‖v‖^2) • v‖^2 := sq_nonneg _
    rw [hT] at this
    have h4 : 0 < (‖v‖^2)^2 := by positivity
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 h4))
  rw [eq_div_iff (by positivity)]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  rw [mul_pow, hT]
  rw [Real.sq_sqrt hnn]
  field_simp

lemma totalCurvature_eq {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) (hr : ∀ t, deriv γ t ≠ 0) (L : ℝ) :
    A.totalCurvature γ L = B.totalCurvature (co γ) L := by
  unfold A.totalCurvature B.totalCurvature
  exact intervalIntegral.integral_congr (fun t _ => integrand_eq h hr t)

/-! ### frames -/

/-- the affine parametrization of a plane -/
noncomputable def fr (p u v : E3) (q : ℝ × ℝ) : E3 := p + q.1 • u + q.2 • v

lemma fr_co (p u v : E3) (q : ℝ × ℝ) :
    WithLp.ofLp (fr p u v q) = WithLp.ofLp p + q.1 • WithLp.ofLp u + q.2 • WithLp.ofLp v := by
  simp [fr]

/-- independence of two vectors, in terms of cross product -/
lemma cross_ne_zero_iff (u v : E3) :
    crossProduct (WithLp.ofLp u) (WithLp.ofLp v) ≠ 0 ↔ ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  exact forall₂_congr fun s t => ⟨fun h hst => h (by simpa using congrArg WithLp.ofLp hst),
    fun h hst => h (WithLp.ofLp_injective 2 (by simpa using hst))⟩

lemma core {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsEmbedding f) {S : Set Y} (hS : Set.range f = S) (C : Set Y) :
    ((interior (f ⁻¹' C)).Nonempty ↔ (interior ((↑) ⁻¹' C : Set S)).Nonempty) ∧
    (Subtype.val '' frontier ((↑) ⁻¹' C : Set S) = f '' frontier (f ⁻¹' C)) := by
  let H : X ≃ₜ S := hf.toHomeomorph.trans (Homeomorph.setCongr hS)
  have hH : ∀ x, (H x : Y) = f x := fun x => rfl
  have hpre : f ⁻¹' C = H ⁻¹' ((↑) ⁻¹' C : Set S) := by ext x; simp [hH]
  rw [hpre, ← H.preimage_interior, ← H.preimage_frontier]
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨x, hx⟩; exact ⟨H x, hx⟩
    · rintro ⟨s, hs⟩; exact ⟨H.symm s, by simpa using hs⟩
  · ext y; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨H.symm s, by simpa using hs, by rw [← hH]; simp⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨H x, hx, rfl⟩

lemma fr_conv (p u v : E3) (x y : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    fr p u v (a • x + b • y) = a • fr p u v x + b • fr p u v y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [fr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

lemma fr_embedding (p u v : E3) (h : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    Topology.IsEmbedding (fr p u v) := by
  let L : ℝ × ℝ →ₗ[ℝ] E3 := (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have := h q.1 q.2 (by simpa [L] using hq)
    exact Prod.ext this.1 this.2
  have h1 := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).isEmbedding
  have h2 := (Homeomorph.addLeft p).isEmbedding.comp h1
  convert h2 using 1
  funext q
  simp [fr, L, add_assoc]


lemma injOn_co (γ : ℝ → E3) (s : Set ℝ) : Set.InjOn (co γ) s ↔ Set.InjOn γ s :=
  ⟨fun h x hx y hy hxy => h hx hy (by simp [co, hxy]),
   fun h x hx y hy hxy => h hx hy (WithLp.ofLp_injective 2 hxy)⟩

lemma range_co (γ : ℝ → E3) : Set.range (co γ) = WithLp.ofLp '' Set.range γ := by
  ext; simp [co]

lemma image_fr_co (p u v : E3) (F : Set (ℝ × ℝ)) :
    (fun q : ℝ × ℝ => WithLp.ofLp p + q.1 • WithLp.ofLp u + q.2 • WithLp.ofLp v) '' F
      = WithLp.ofLp '' (fr p u v '' F) := by
  rw [Set.image_image]; simp only [fr_co]

lemma plane_equiv (γ : ℝ → E3) (L : ℝ) :
    A.IsConvexPlaneCurve γ L ↔ B.IsConvexPlaneCurve (co γ) L := by
  unfold A.IsConvexPlaneCurve B.IsConvexPlaneCurve
  rw [injOn_co, range_co]
  constructor
  · rintro ⟨P, hP, hγP, hinj, C, hCP, hCc, hCi, hCf⟩
    refine ⟨hinj, ?_⟩
    have hp0 : γ 0 ∈ P := hγP 0
    let b := Module.finBasisOfFinrankEq ℝ P.direction hP
    set u : E3 := (b 0 : E3) with hu
    set v : E3 := (b 1 : E3) with hv
    have hind : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0 := by
      intro s t hst
      have h1 : s • b 0 + t • b 1 = 0 := Subtype.ext (by simpa [hu, hv] using hst)
      have := Fintype.linearIndependent_iff.1 b.linearIndependent ![s, t]
        (by simpa [Fin.sum_univ_two] using h1)
      exact ⟨by simpa using this 0, by simpa using this 1⟩
    have hrange : Set.range (fr (γ 0) u v) = P := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        have hu' : u ∈ P.direction := (b 0).2
        have hv' : v ∈ P.direction := (b 1).2
        have : q.1 • u + q.2 • v ∈ P.direction :=
          P.direction.add_mem (P.direction.smul_mem _ hu') (P.direction.smul_mem _ hv')
        have := AffineSubspace.vadd_mem_of_mem_direction this hp0
        simpa [fr, add_assoc, add_comm] using this
      · intro hx
        have hxd : x -ᵥ γ 0 ∈ P.direction := AffineSubspace.vsub_mem_direction hx hp0
        have hs := b.sum_repr ⟨_, hxd⟩
        have hs' := congrArg Subtype.val hs
        simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at hs'
        refine ⟨(b.repr ⟨_, hxd⟩ 0, b.repr ⟨_, hxd⟩ 1), ?_⟩
        simp only [fr, ← hu, ← hv]
        rw [add_assoc, hs']
        simp
    have hemb := fr_embedding (γ 0) u v hind
    obtain ⟨hi, hf⟩ := core hemb hrange C
    refine ⟨WithLp.ofLp (γ 0), WithLp.ofLp u, WithLp.ofLp v, fr (γ 0) u v ⁻¹' C,
      (cross_ne_zero_iff u v).2 hind, ?_, hi.2 hCi, ?_⟩
    · intro x hx y hy a b' ha hb hab
      show fr (γ 0) u v (a • x + b' • y) ∈ C
      rw [fr_conv _ _ _ _ _ hab]
      exact hCc hx hy ha hb hab
    · rw [image_fr_co, ← hf, ← hCf]
      rfl
  · rintro ⟨hinj, p, u, v, K, hc, hK, hKi, hr⟩
    set p' : E3 := WithLp.toLp 2 p
    set u' : E3 := WithLp.toLp 2 u
    set v' : E3 := WithLp.toLp 2 v
    have hind : ∀ s t : ℝ, s • u' + t • v' = 0 → s = 0 ∧ t = 0 :=
      (cross_ne_zero_iff u' v').1 (by simpa [u', v'] using hc)
    have hr' : Set.range γ = fr p' u' v' '' frontier K := by
      have e : (fun q : ℝ × ℝ => p + q.1 • u + q.2 • v) =
          fun q : ℝ × ℝ => WithLp.ofLp p' + q.1 • WithLp.ofLp u' + q.2 • WithLp.ofLp v' := rfl
      rw [e, image_fr_co] at hr
      exact (WithLp.ofLp_injective 2).image_injective hr
    have hemb := fr_embedding p' u' v' hind
    have hli : LinearIndependent ℝ ![u', v'] := LinearIndependent.pair_iff.2 hind
    let P : AffineSubspace ℝ E3 := AffineSubspace.mk' p' (Submodule.span ℝ {u', v'})
    have hmem : ∀ x, x ∈ P ↔ ∃ q, fr p' u' v' q = x := by
      intro x
      rw [AffineSubspace.mem_mk', Submodule.mem_span_pair]
      constructor
      · rintro ⟨a, b, h⟩
        exact ⟨(a, b), by simp only [fr]; rw [add_assoc, h]; simp⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q.1, q.2, by simp [fr, add_assoc]⟩
    have hrange : Set.range (fr p' u' v') = P := by
      ext x; exact (hmem x).symm
    obtain ⟨hi, hf⟩ := core hemb hrange (fr p' u' v' '' K)
    have hpre : fr p' u' v' ⁻¹' (fr p' u' v' '' K) = K := hemb.injective.preimage_image K
    rw [hpre] at hi hf
    refine ⟨P, ?_, ?_, ?_, fr p' u' v' '' K, ?_, ?_, hi.1 hKi, ?_⟩
    · rw [AffineSubspace.direction_mk']
      have := finrank_span_eq_card hli
      have e : Set.range ![u', v'] = {u', v'} := by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]; simp; exact Set.pair_comm _ _
      rw [e] at this
      simpa using this
    · intro t
      have : γ t ∈ Set.range γ := ⟨t, rfl⟩
      rw [hr'] at this
      obtain ⟨q, _, hq⟩ := this
      exact (hmem _).2 ⟨q, hq⟩
    · exact hinj
    · rintro _ ⟨q, _, rfl⟩
      exact (hmem _).2 ⟨q, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b' ha hb hab
      exact ⟨a • x + b' • y, hK hx hy ha hb hab, fr_conv _ _ _ _ _ hab⟩
    · rw [hr', ← hf]
      rfl

/-- Both statements say the same thing about a curve `γ` (A) and its coordinates `co γ` (B). -/
lemma conclusion_iff {γ : ℝ → E3} (h : ContDiff ℝ ∞ γ) (hr : ∀ t, deriv γ t ≠ 0) (L : ℝ) :
    (2 * π ≤ A.totalCurvature γ L ∧ (A.totalCurvature γ L = 2 * π ↔ A.IsConvexPlaneCurve γ L)) ↔
    (2 * π ≤ B.totalCurvature (co γ) L ∧
      (B.totalCurvature (co γ) L = 2 * π ↔ B.IsConvexPlaneCurve (co γ) L)) := by
  rw [totalCurvature_eq h hr, plane_equiv]

end TuriMath.FenchelTheorem.Equiv

namespace TuriMath.FenchelTheorem
open Equiv

/-- **A ↔ B for Fenchel's theorem**: matching the two statements, curve by curve. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA γ' T hcd hreg hT hper
    let γ : ℝ → E3 := fun t => WithLp.toLp 2 (γ' t)
    have hco : co γ = γ' := rfl
    rw [← hco] at hcd hreg hper ⊢
    have h1 : ContDiff ℝ ∞ γ := (contDiff_co_iff γ).1 hcd
    have hd := differentiable_of h1
    have h2 : ∀ t, deriv γ t ≠ 0 := fun t => (deriv_ne_zero_iff hd t).1 (hreg t)
    have h3 : Function.Periodic γ T := (periodic_co γ T).1 hper
    exact (conclusion_iff h1 h2 T).1 (hA γ T hT h1 h3 h2)
  · intro hB γ L hL h1 hper hreg
    have hd := differentiable_of h1
    have := hB (co γ) L (contDiff_co h1) (fun t => (deriv_ne_zero_iff hd t).2 (hreg t)) hL
      ((periodic_co γ L).2 hper)
    exact (conclusion_iff h1 hreg L).2 this

end TuriMath.FenchelTheorem
