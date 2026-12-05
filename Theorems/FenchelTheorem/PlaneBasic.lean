import Theorems.FenchelTheorem.PlaneDefs
import Theorems.FenchelTheorem.Angle

/-!
# Basic facts on smooth closed plane curves (Euler, helper)
-/

open scoped ContDiff
open Real Complex

namespace TuriMath.FenchelTheorem.Plane

variable {z : ℝ → ℂ} {L : ℝ}

lemma Closed.deriv_smooth (h : Closed z L) : ContDiff ℝ ∞ (deriv z) := by
  simpa using h.smooth.iterate_deriv 1

lemma Closed.norm_pos (h : Closed z L) (t : ℝ) : 0 < ‖deriv z t‖ := norm_pos_iff.2 (h.regular t)

lemma Closed.deriv_periodic (h : Closed z L) : Function.Periodic (deriv z) L := by
  intro t
  have hh := deriv_comp_add_const (f := z) (a := L) (x := t)
  rw [show (fun x => z (x + L)) = z from funext h.periodic] at hh
  exact hh.symm

lemma Closed.utan_smooth (h : Closed z L) : ContDiff ℝ ∞ (utan z) := by
  unfold utan
  exact ((h.deriv_smooth.norm ℝ h.regular).inv (fun t => (h.norm_pos t).ne')).smul h.deriv_smooth

lemma Closed.norm_utan (h : Closed z L) (t : ℝ) : ‖utan z t‖ = 1 := by
  simp [utan, norm_smul, (h.norm_pos t).ne']

lemma Closed.utan_periodic (h : Closed z L) : Function.Periodic (utan z) L := by
  intro t; simp [utan, h.deriv_periodic t]

lemma Closed.deriv_eq (h : Closed z L) (t : ℝ) : deriv z t = (‖deriv z t‖ : ℂ) * utan z t := by
  simp only [utan, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (h.norm_pos t).ne']; simp

lemma Closed.integral_speed_utan (h : Closed z L) :
    ∫ t in (0 : ℝ)..L, (‖deriv z t‖ : ℂ) * utan z t = 0 := by
  simp only [← h.deriv_eq]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => (h.smooth.differentiable (by simp)) t)
    ((h.deriv_smooth.continuous).intervalIntegrable 0 L)]
  have := h.periodic 0
  simp at this; simp [this]

/-- A smooth closed curve comes with an angle function of its unit tangent. -/
structure AngleData (z : ℝ → ℂ) (L : ℝ) where
  θ : ℝ → ℝ
  hasDeriv : ∀ t, HasDerivAt θ (angSpeed (utan z) t) t
  eq : ∀ t, utan z t = exp (θ t * I)
  k : ℤ
  turn : ∀ t, θ (t + L) = θ t + 2 * π * k

lemma Closed.angleData (h : Closed z L) : Nonempty (AngleData z L) := by
  obtain ⟨θ, hd, he⟩ := exists_lift (h.utan_smooth.of_le (by simp)) h.norm_utan
  obtain ⟨k, hk⟩ := lift_periodic (h.utan_smooth.of_le (by simp)) h.utan_periodic hd he
  exact ⟨⟨θ, hd, he, k, hk⟩⟩

lemma AngleData.deriv_θ (a : AngleData z L) (t : ℝ) : deriv a.θ t = angSpeed (utan z) t :=
  (a.hasDeriv t).deriv

lemma AngleData.continuous (a : AngleData z L) : Continuous a.θ :=
  continuous_iff_continuousAt.2 fun t => (a.hasDeriv t).continuousAt

lemma Closed.continuous_angSpeed (h : Closed z L) : Continuous (angSpeed (utan z)) :=
  Plane.continuous_angSpeed (h.utan_smooth.of_le (by simp))

/-- Total curvature is the total variation of the tangent angle. -/
lemma Closed.totalC_eq (h : Closed z L) :
    totalC z L = ∫ t in (0 : ℝ)..L, |angSpeed (utan z) t| := by
  unfold totalC
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  exact norm_deriv_unit (h.utan_smooth.of_le (by simp)) h.norm_utan t

/-- The net turning `∫ θ' = 2πk`. -/
lemma AngleData.integral (a : AngleData z L) (h : Closed z L) :
    ∫ t in (0 : ℝ)..L, angSpeed (utan z) t = 2 * π * a.k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => a.hasDeriv t)
    (h.continuous_angSpeed.intervalIntegrable 0 L)]
  have := a.turn 0
  simp at this; linarith

/-- The angular speed in terms of `z' , z''`. -/
lemma Closed.angSpeed_eq (h : Closed z L) (t : ℝ) :
    angSpeed (utan z) t =
      ((starRingEnd ℂ) (deriv z t) * deriv (deriv z) t).im / ‖deriv z t‖ ^ 2 := by
  have hn : ContDiff ℝ ∞ (fun s => ‖deriv z s‖⁻¹) :=
    (h.deriv_smooth.norm ℝ h.regular).inv (fun s => (h.norm_pos s).ne')
  have h1 : HasDerivAt (fun s => ‖deriv z s‖⁻¹) (deriv (fun s => ‖deriv z s‖⁻¹) t) t :=
    ((hn.differentiable (by simp)) t).hasDerivAt
  have h2 : HasDerivAt (deriv z) (deriv (deriv z) t) t :=
    ((h.deriv_smooth.differentiable (by simp)) t).hasDerivAt
  have h3 : HasDerivAt (utan z) (‖deriv z t‖⁻¹ • deriv (deriv z) t +
      deriv (fun s => ‖deriv z s‖⁻¹) t • deriv z t) t := h1.smul h2
  unfold angSpeed
  rw [h3.deriv]
  set n := ‖deriv z t‖
  set c := deriv (fun s => ‖deriv z s‖⁻¹) t
  have hnz : n ≠ 0 := (h.norm_pos t).ne'
  have hsq : ((starRingEnd ℂ) (deriv z t) * deriv z t).im = 0 := by
    rw [mul_comm, Complex.mul_conj]; simp
  simp only [utan, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_add]
  have e1 : (↑n⁻¹ * (starRingEnd ℂ) (deriv z t) * (↑n⁻¹ * deriv (deriv z) t)) =
      ((n⁻¹ * n⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (deriv z t) * deriv (deriv z) t) := by
    push_cast; ring
  have e2 : (↑n⁻¹ * (starRingEnd ℂ) (deriv z t) * (↑c * deriv z t)) =
      ((n⁻¹ * c : ℝ) : ℂ) * ((starRingEnd ℂ) (deriv z t) * deriv z t) := by
    push_cast; ring
  rw [e1, e2, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hsq]
  field_simp
  ring

end TuriMath.FenchelTheorem.Plane
