-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.QuantumBounds.QuaternionicDeutschEquality

open scoped Quaternion

section

universe u v w

private def toUpstreamHilbert {Q : Type u} [NormedAddCommGroup Q] [Module ℍᵐᵒᵖ Q]
    (h : QuaternionicDeutschTarget.RightHilbert Q) :
    D5.S3.QuantumBounds.QuaternionicDeutschEquality.RightHilbert Q where
  inner := h.inner
  self_real := h.self_real
  self_nonneg := h.self_nonneg
  definite := h.definite
  add_left := h.add_left
  right_linear := h.right_linear
  conjugate_symmetry := h.conjugate_symmetry
  norm_eq := h.norm_eq

private def fromUpstreamHilbert {Q : Type u} [NormedAddCommGroup Q] [Module ℍᵐᵒᵖ Q]
    (h : D5.S3.QuantumBounds.QuaternionicDeutschEquality.RightHilbert Q) :
    QuaternionicDeutschTarget.RightHilbert Q where
  inner := h.inner
  self_real := h.self_real
  self_nonneg := h.self_nonneg
  definite := h.definite
  add_left := h.add_left
  right_linear := h.right_linear
  conjugate_symmetry := h.conjugate_symmetry
  norm_eq := h.norm_eq

private theorem quaternionicDeutschProof : wishpool_target_prop.{u,v,w} := by
  have hResult := D5.S3.QuantumBounds.QuaternionicDeutschEquality.result.{u,v,w}
  unfold D5.S3.QuantumBounds.QuaternionicDeutschEquality.claim at hResult
  obtain ⟨hModel, hClassify⟩ := hResult
  unfold wishpool_target_prop
  constructor
  · unfold D5.S3.QuantumBounds.QuaternionicDeutschEquality.equalityModelExists at hModel
    unfold QuaternionicDeutschTarget.equalityModelExists
    obtain ⟨Q, normQ, modQ, completeQ, h, Ω, Δ, measurableΩ, measurableΔ,
      μ, ν, τ, ω, x, hProperties⟩ := hModel
    exact ⟨Q, normQ, modQ, completeQ, fromUpstreamHilbert h, Ω, Δ, measurableΩ, measurableΔ,
      μ, ν, τ, ω, x, hProperties⟩
  · intro Q normQ modQ completeQ h Ω Δ measurableΩ measurableΔ μ ν τ ω hτ hω bτ bω
    let hUp := toUpstreamHilbert h
    have hτUp : D5.S3.QuantumBounds.QuaternionicDeutschEquality.ContinuousParseval hUp μ τ := hτ
    have hωUp : D5.S3.QuantumBounds.QuaternionicDeutschEquality.ContinuousParseval hUp ν ω := hω
    exact hClassify Q normQ modQ completeQ hUp Ω Δ measurableΩ measurableΔ μ ν τ ω
      hτUp hωUp bτ bω

end

theorem wishpool_solution : wishpool_target_prop := quaternionicDeutschProof
