import Theorems.FenchelTheorem.PlaneDefs
import Theorems.FenchelTheorem.Equiv
/-!
# Fenchel's theorem: from curves in a plane of ℝ³ to complex coordinates (Euler, helper)

A curve `γ = p + Φ ∘ z` with `Φ : ℂ →ₗᵢ[ℝ] E3` a linear isometry has the same smoothness,
regularity, periodicity and total curvature as `z` (`transfer`), and is a convex plane curve
in the sense of statement A exactly when `z` is convex in complex coordinates (`toA`, `ofA`).
A curve orthogonal to a fixed vector has such coordinates (`ofPlanar`).
-/

open scoped ContDiff
open Real
namespace TuriMath.FenchelTheorem.Reduction
open Plane

abbrev E3 := A.E3

/-- The linear isometry `ℂ → E3`, `w ↦ re w • u + im w • v`, for orthonormal `u, v`. -/
noncomputable def mkΦ (u v : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ℂ →ₗᵢ[ℝ] E3 where
  toLinearMap := Complex.reLm.smulRight u + Complex.imLm.smulRight v
  norm_map' := by
    intro w
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe, Complex.imLm_coe]
    have h1 : ‖w.re • u + w.im • v‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, huv, hu, hv,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, conj_trivial]
      rw [sq_abs, sq_abs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

lemma mkΦ_apply (u v : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (w : ℂ) :
    mkΦ u v hu hv huv w = w.re • u + w.im • v := rfl

/-- Every 2-dimensional subspace of `E3` is the range of a linear isometry from `ℂ`. -/
lemma frame (D : Submodule ℝ E3) (hD : Module.finrank ℝ D = 2) :
    ∃ Φ : ℂ →ₗᵢ[ℝ] E3, ∀ x, x ∈ D ↔ ∃ w, Φ w = x := by
  let b := (stdOrthonormalBasis ℝ D).reindex (finCongr hD)
  have ho := b.orthonormal
  have hu : ‖(b 0 : E3)‖ = 1 := by rw [← ho.1 0]; rfl
  have hv : ‖(b 1 : E3)‖ = 1 := by rw [← ho.1 1]; rfl
  have huv : inner ℝ (b 0 : E3) (b 1 : E3) = 0 := by
    rw [← Submodule.coe_inner]; exact ho.2 (by decide)
  refine ⟨mkΦ _ _ hu hv huv, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hs := b.sum_repr' ⟨x, hx⟩
    have hs' := congrArg Subtype.val hs
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at hs'
    refine ⟨(inner ℝ (b 0) (⟨x, hx⟩ : D) : ℂ) + (inner ℝ (b 1) (⟨x, hx⟩ : D) : ℂ) * Complex.I, ?_⟩
    rw [mkΦ_apply]
    simpa using hs'
  · rintro ⟨w, rfl⟩
    rw [mkΦ_apply]
    exact D.add_mem (D.smul_mem _ (b 0).2) (D.smul_mem _ (b 1).2)


/-- (R-c) A curve orthogonal to a fixed nonzero vector lies in a plane. -/
theorem ofPlanar {γ : ℝ → A.E3} (e : A.E3) (he : e ≠ 0) (h : ∀ t, inner ℝ (γ t - γ 0) e = 0) :
    ∃ (Φ : ℂ →ₗᵢ[ℝ] A.E3) (z : ℝ → ℂ), ∀ t, γ t = γ 0 + Φ (z t) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  obtain ⟨Φ, hΦ⟩ := frame (ℝ ∙ e)ᗮ (Submodule.finrank_orthogonal_span_singleton he)
  have hmem : ∀ t, ∃ w, Φ w = γ t - γ 0 := fun t =>
    (hΦ _).1 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [real_inner_comm]; exact h t))
  choose z hz using hmem
  exact ⟨Φ, z, fun t => by rw [hz]; abel⟩

/-- the affine map `w ↦ p + Φ w` -/
lemma aff_conv (Φ : ℂ →ₗᵢ[ℝ] E3) (p : E3) (x y : ℂ) {a b : ℝ} (hab : a + b = 1) :
    p + Φ (a • x + b • y) = a • (p + Φ x) + b • (p + Φ y) := by
  obtain rfl : b = 1 - a := by linarith
  rw [map_add, map_smul, map_smul]
  module

lemma aff_embedding (Φ : ℂ →ₗᵢ[ℝ] E3) (p : E3) : Topology.IsEmbedding (fun w => p + Φ w) :=
  (Homeomorph.addLeft p).isEmbedding.comp Φ.isometry.isEmbedding

lemma aff_injective (Φ : ℂ →ₗᵢ[ℝ] E3) (p : E3) : Function.Injective (fun w => p + Φ w) :=
  fun _ _ h => Φ.injective (add_left_cancel h)

/-- (R-a) A convex curve in coordinates is a convex plane curve in ℝ³. -/
theorem toA {γ : ℝ → A.E3} {L : ℝ} (Φ : ℂ →ₗᵢ[ℝ] A.E3) (p : A.E3) (z : ℝ → ℂ)
    (hz : ∀ t, γ t = p + Φ (z t)) (hc : IsConvexC z L) : A.IsConvexPlaneCurve γ L := by
  obtain ⟨hinj, C, hC, hCi, hCf⟩ := hc
  set f : ℂ → E3 := fun w => p + Φ w with hf
  let P : AffineSubspace ℝ E3 := AffineSubspace.mk' p (LinearMap.range Φ.toLinearMap)
  have hmem : ∀ x, x ∈ P ↔ ∃ w, f w = x := by
    intro x
    rw [AffineSubspace.mem_mk', LinearMap.mem_range]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, by simp only [hf]; rw [show Φ w = Φ.toLinearMap w from rfl, hw]; simp⟩
    · rintro ⟨w, rfl⟩; exact ⟨w, by simp [hf]⟩
  have hrange : Set.range f = P := by ext x; exact (hmem x).symm
  have hemb := aff_embedding Φ p
  obtain ⟨hi, hfr⟩ := Equiv.core hemb hrange (f '' C)
  have hpre : f ⁻¹' (f '' C) = C := (aff_injective Φ p).preimage_image C
  rw [hpre] at hi hfr
  have hγ : γ = f ∘ z := funext hz
  refine ⟨P, ?_, ?_, ?_, f '' C, ?_, ?_, hi.1 hCi, ?_⟩
  · rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj Φ.injective,
      Complex.finrank_real_complex]
  · intro t; exact (hmem _).2 ⟨z t, (hz t).symm⟩
  · intro a ha b hb hab
    rw [hγ] at hab
    exact hinj ha hb (aff_injective Φ p hab)
  · rintro _ ⟨w, _, rfl⟩; exact (hmem _).2 ⟨w, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hC hx hy ha hb hab, aff_conv Φ p x y hab⟩
  · have e : (fun w => p + Φ w) '' frontier C = Set.range γ := by
      rw [hCf, hγ, Set.range_comp]
    exact hfr.trans e

/-- (R-b) A convex plane curve in ℝ³ has convex coordinates. -/
theorem ofA {γ : ℝ → A.E3} {L : ℝ} (h : A.IsConvexPlaneCurve γ L) :
    ∃ (Φ : ℂ →ₗᵢ[ℝ] A.E3) (p : A.E3) (z : ℝ → ℂ), (∀ t, γ t = p + Φ (z t)) ∧ IsConvexC z L := by
  obtain ⟨P, hP, hγP, hinj, C, hCP, hCc, hCi, hCf⟩ := h
  obtain ⟨Φ, hΦ⟩ := frame P.direction hP
  set p := γ 0
  have hp : p ∈ P := hγP 0
  set f : ℂ → E3 := fun w => p + Φ w with hf
  have hmem : ∀ x, x ∈ P ↔ ∃ w, f w = x := by
    intro x
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp, hΦ]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, by simp only [hf, hw, vsub_eq_sub]; abel⟩
    · rintro ⟨w, rfl⟩; exact ⟨w, by simp [hf]⟩
  have hrange : Set.range f = P := by ext x; exact (hmem x).symm
  have hzex : ∀ t, ∃ w, f w = γ t := fun t => (hmem _).1 (hγP t)
  choose z hz using hzex
  have hγ : γ = f ∘ z := funext fun t => (hz t).symm
  have hemb := aff_embedding Φ p
  obtain ⟨hi, hfr⟩ := Equiv.core hemb hrange C
  refine ⟨Φ, p, z, fun t => (hz t).symm, ?_, f ⁻¹' C, ?_, hi.2 hCi, ?_⟩
  · intro a ha b hb hab
    exact hinj ha hb (by rw [← hz a, ← hz b, hab])
  · intro x hx y hy a b ha hb hab
    show p + Φ (a • x + b • y) ∈ C
    rw [aff_conv Φ p x y hab]
    exact hCc hx hy ha hb hab
  · apply (aff_injective Φ p).image_injective
    show f '' frontier (f ⁻¹' C) = f '' Set.range z
    rw [← hfr, ← Set.range_comp, ← hγ]
    exact hCf


/-- A continuous linear left inverse of a linear isometry `ℂ → E3`. -/
lemma exists_left_inv (Φ : ℂ →ₗᵢ[ℝ] E3) : ∃ Ψ : E3 →L[ℝ] ℂ, ∀ w, Ψ (Φ w) = w := by
  refine ⟨(innerSL ℝ (Φ 1)).smulRight (1 : ℂ) + (innerSL ℝ (Φ Complex.I)).smulRight Complex.I,
    fun w => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LinearIsometry.inner_map_map]
  apply Complex.ext <;> simp [Complex.inner]

lemma hasDerivAt_comp_Φ (Φ : ℂ →ₗᵢ[ℝ] E3) {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => Φ (f s)) (Φ f') t :=
  Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- (R-d) Smoothness, regularity, periodicity and total curvature transfer to coordinates. -/
theorem transfer {γ : ℝ → A.E3} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ L) (hreg : ∀ t, deriv γ t ≠ 0)
    (Φ : ℂ →ₗᵢ[ℝ] A.E3) (p : A.E3) (z : ℝ → ℂ) (hz : ∀ t, γ t = p + Φ (z t)) :
    Closed z L ∧ A.totalCurvature γ L = totalC z L := by
  obtain ⟨Ψ, hΨ⟩ := exists_left_inv Φ
  have hzΨ : z = fun t => Ψ (γ t - p) := funext fun t => by rw [hz]; simp [hΨ]
  have hzs : ContDiff ℝ ∞ z := by
    rw [hzΨ]; exact Ψ.contDiff.comp (hγ.sub contDiff_const)
  have hzd : Differentiable ℝ z := hzs.differentiable (by simp)
  have hγe : γ = fun t => p + Φ (z t) := funext hz
  have hd : ∀ t, deriv γ t = Φ (deriv z t) := by
    intro t
    rw [hγe]
    exact ((hasDerivAt_comp_Φ Φ (hzd t).hasDerivAt).const_add p).deriv
  have hzreg : ∀ t, deriv z t ≠ 0 := by
    intro t h0; apply hreg t; rw [hd, h0, map_zero]
  have hzper : Function.Periodic z L := by
    intro t; rw [hzΨ]; simp only [hper t]
  refine ⟨⟨hL, hzs, hzreg, hzper⟩, ?_⟩
  have hdz : ContDiff ℝ ∞ (deriv z) := by simpa using hzs.iterate_deriv 1
  have hnz : ContDiff ℝ ∞ (fun t => ‖deriv z t‖) := hdz.norm ℝ hzreg
  have hut : ContDiff ℝ ∞ (utan z) := by
    unfold utan
    exact (hnz.inv (fun t => norm_ne_zero_iff.2 (hzreg t))).smul hdz
  have hutd : Differentiable ℝ (utan z) := hut.differentiable (by simp)
  have hT : A.unitTangent γ = fun t => Φ (utan z t) := by
    funext t
    simp only [A.unitTangent, utan, hd, LinearIsometry.norm_map, map_smul]
  have hT' : ∀ t, deriv (A.unitTangent γ) t = Φ (deriv (utan z) t) := by
    intro t; rw [hT]; exact (hasDerivAt_comp_Φ Φ (hutd t).hasDerivAt).deriv
  unfold A.totalCurvature totalC
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [A.curvature]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hreg t)), hT', LinearIsometry.norm_map]

end TuriMath.FenchelTheorem.Reduction
