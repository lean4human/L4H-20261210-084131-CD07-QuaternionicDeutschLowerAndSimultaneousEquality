import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory
open scoped Quaternion ENNReal

universe u v w

/-- Definition 1.9. Completeness for the given norm is required in the target. -/
structure QuaternionicDeutschTarget.RightHilbert
    (Q : Type u) [NormedAddCommGroup Q] [Module ℍᵐᵒᵖ Q] where
  inner : Q → Q → ℍ
  self_real : ∀ x : Q, inner x x = ((inner x x).re : ℍ)
  self_nonneg : ∀ x : Q, 0 ≤ (inner x x).re
  definite : ∀ x : Q, inner x x = 0 → x = 0
  add_left : ∀ x y z : Q, inner (x + y) z = inner x z + inner y z
  right_linear : ∀ (x y : Q) (q : ℍ),
    inner x ((MulOpposite.op q) • y) = inner x y * q
  conjugate_symmetry : ∀ x y : Q, inner x y = star (inner y x)
  norm_eq : ∀ x : Q, ‖x‖ = Real.sqrt (inner x x).re

variable {Q : Type u} [NormedAddCommGroup Q] [Module ℍᵐᵒᵖ Q]
variable {Ω : Type v} {Δ : Type w} [MeasurableSpace Ω] [MeasurableSpace Δ]

/-- Definition 2.7, using the Borel measurable space on the quaternions. -/
def QuaternionicDeutschTarget.ContinuousParseval
    (h : QuaternionicDeutschTarget.RightHilbert Q) (μ : Measure Ω) (τ : Ω → Q) : Prop :=
  letI : MeasurableSpace ℍ := borel ℍ
  (∀ x : Q, Measurable (fun α : Ω => h.inner (τ α) x)) ∧
    ∀ x : Q, (∫⁻ α : Ω, ENNReal.ofReal (‖h.inner (τ α) x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖x‖ ^ 2)

/-- Definition 2.8 requires a norm bound at every index. -/
def QuaternionicDeutschTarget.OneBounded (τ : Ω → Q) : Prop :=
  ∀ α : Ω, ‖τ α‖ ≤ 1

def QuaternionicDeutschTarget.EntropyDomain
    (h : QuaternionicDeutschTarget.RightHilbert Q) (τ : Ω → Q) : Set Q :=
  {x : Q | ∀ α : Ω, h.inner (τ α) x ≠ 0}

noncomputable def QuaternionicDeutschTarget.unitVector (x : Q) : Q :=
  (MulOpposite.op ((‖x‖⁻¹ : ℝ) : ℍ)) • x

noncomputable def QuaternionicDeutschTarget.density
    (h : QuaternionicDeutschTarget.RightHilbert Q) (τ : Ω → Q) (x : Q) (α : Ω) : ℝ :=
  ‖h.inner (τ α) (QuaternionicDeutschTarget.unitVector x)‖ ^ 2

/-- The nonnegative integral retains infinite entropy. -/
noncomputable def QuaternionicDeutschTarget.entropy
    (h : QuaternionicDeutschTarget.RightHilbert Q) (μ : Measure Ω) (τ : Ω → Q) (x : Q) : ℝ≥0∞ :=
  ∫⁻ α : Ω, ENNReal.ofReal
    (-(QuaternionicDeutschTarget.density h τ x α) * Real.log (QuaternionicDeutschTarget.density h τ x α)) ∂μ

/-- Equation (11) takes the pointwise supremum over all index pairs. -/
noncomputable def QuaternionicDeutschTarget.overlap
    (h : QuaternionicDeutschTarget.RightHilbert Q) (τ : Ω → Q) (ω : Δ → Q) : ℝ :=
  sSup (Set.range (fun z : Ω × Δ => ‖h.inner (τ z.1) (ω z.2)‖))

noncomputable def QuaternionicDeutschTarget.deutschEndpoint
    (h : QuaternionicDeutschTarget.RightHilbert Q) (τ : Ω → Q) (ω : Δ → Q) : ℝ≥0∞ :=
  ENNReal.ofReal (-2 * Real.log ((1 + QuaternionicDeutschTarget.overlap h τ ω) / 2))

def QuaternionicDeutschTarget.lowerEquality
    (h : QuaternionicDeutschTarget.RightHilbert Q) (μ : Measure Ω) (ν : Measure Δ)
    (τ : Ω → Q) (ω : Δ → Q) (x : Q) : Prop :=
  QuaternionicDeutschTarget.entropy h μ τ x + QuaternionicDeutschTarget.entropy h ν ω x =
    QuaternionicDeutschTarget.deutschEndpoint h τ ω

def QuaternionicDeutschTarget.rigid
    (μ : Measure Ω) (ν : Measure Δ) (τ : Ω → Q) (ω : Δ → Q) : Prop :=
  Module.rank ℍᵐᵒᵖ Q = 1 ∧ (∀ᵐ α ∂μ, ‖τ α‖ = 1) ∧ (∀ᵐ β ∂ν, ‖ω β‖ = 1)

/-- At simultaneous equality both masses and the overlap are one and both entropies are zero. -/
def QuaternionicDeutschTarget.simultaneousEquality
    (h : QuaternionicDeutschTarget.RightHilbert Q) (μ : Measure Ω) (ν : Measure Δ)
    (τ : Ω → Q) (ω : Δ → Q) (x : Q) : Prop :=
  μ Set.univ = 1 ∧ ν Set.univ = 1 ∧ QuaternionicDeutschTarget.overlap h τ ω = 1 ∧
    QuaternionicDeutschTarget.entropy h μ τ x = 0 ∧ QuaternionicDeutschTarget.entropy h ν ω x = 0

def QuaternionicDeutschTarget.equalityModelExists : Prop :=
  ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : Module ℍᵐᵒᵖ Q)
    (_ : CompleteSpace Q) (h : QuaternionicDeutschTarget.RightHilbert Q)
    (Ω : Type v) (Δ : Type w) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Δ)
    (μ : Measure Ω) (ν : Measure Δ) (τ : Ω → Q) (ω : Δ → Q) (x : Q),
    QuaternionicDeutschTarget.ContinuousParseval h μ τ ∧ QuaternionicDeutschTarget.ContinuousParseval h ν ω ∧
    QuaternionicDeutschTarget.OneBounded τ ∧ QuaternionicDeutschTarget.OneBounded ω ∧ x ≠ 0 ∧
    x ∈ QuaternionicDeutschTarget.EntropyDomain h τ ∧
    x ∈ QuaternionicDeutschTarget.EntropyDomain h ω ∧
    QuaternionicDeutschTarget.lowerEquality h μ ν τ ω x

/-- Krishna, arXiv:2610.35881v1, Question 2.12, lower and simultaneous equality in (11). -/
def wishpool_target_prop : Prop :=
  QuaternionicDeutschTarget.equalityModelExists.{u,v,w} ∧
  ∀ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : Module ℍᵐᵒᵖ Q)
    (_ : CompleteSpace Q) (h : QuaternionicDeutschTarget.RightHilbert Q)
    (Ω : Type v) (Δ : Type w) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Δ)
    (μ : Measure Ω) (ν : Measure Δ) (τ : Ω → Q) (ω : Δ → Q),
    QuaternionicDeutschTarget.ContinuousParseval h μ τ → QuaternionicDeutschTarget.ContinuousParseval h ν ω →
    QuaternionicDeutschTarget.OneBounded τ → QuaternionicDeutschTarget.OneBounded ω →
    (∀ x : Q, x ≠ 0 → x ∈ QuaternionicDeutschTarget.EntropyDomain h τ →
      x ∈ QuaternionicDeutschTarget.EntropyDomain h ω →
      (QuaternionicDeutschTarget.lowerEquality h μ ν τ ω x ↔
        QuaternionicDeutschTarget.rigid μ ν τ ω) ∧
      (QuaternionicDeutschTarget.lowerEquality h μ ν τ ω x →
        QuaternionicDeutschTarget.simultaneousEquality h μ ν τ ω x)) ∧
    ((∃ x : Q, x ≠ 0 ∧ x ∈ QuaternionicDeutschTarget.EntropyDomain h τ ∧
        x ∈ QuaternionicDeutschTarget.EntropyDomain h ω ∧
        QuaternionicDeutschTarget.lowerEquality h μ ν τ ω x) ↔
      QuaternionicDeutschTarget.rigid μ ν τ ω ∧ (∀ α : Ω, τ α ≠ 0) ∧ (∀ β : Δ, ω β ≠ 0))
