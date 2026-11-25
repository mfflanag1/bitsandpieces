/- Adapted from the PNT+ project at commit 1c5e8ec2a860aa9aa1074a70a758b03b4c597183. Apache License 2.0. -/
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
