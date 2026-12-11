import Lean

namespace CompositionalAttenuationChallenge

/-- Prove the end-to-end bound using the three local bounds. -/
theorem attenuation_budget
    (d p n y a b c : Nat)
    (phononic_bound : p ≤ a * d)
    (perceptual_bound : n ≤ b * p)
    (control_bound : y ≤ c * n) :
    y ≤ c * (b * (a * d)) := by
  calc
    y ≤ c * n := control_bound
    _ ≤ c * (b * p) := Nat.mul_le_mul (Nat.le_refl c) perceptual_bound
    _ ≤ c * (b * (a * d)) :=
      Nat.mul_le_mul (Nat.le_refl c)
        (Nat.mul_le_mul (Nat.le_refl b) phononic_bound)

end CompositionalAttenuationChallenge
