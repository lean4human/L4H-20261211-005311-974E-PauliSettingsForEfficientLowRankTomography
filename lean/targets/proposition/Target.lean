import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∀ n r k : ℕ,
            let d : ℕ := 2 ^ n
            let D : ℕ := 2 * r * d - r ^ 2 - 1
            0 < r → r < d → 0 < k →
            C * ((r : ℝ) + 1) * Real.log (2 * (D : ℝ) / δ) ≤ (k : ℝ) →
            let BitString := Fin n → Fin 2
            let Setting := Fin n → Fin 3
            let Operator := Matrix BitString BitString ℂ
            let Information := Matrix (Fin D) (Fin D) ℝ
            let localEigenvector : Fin 3 → Fin 2 → Fin 2 → ℂ :=
              fun axis outcome bit =>
                if axis = 2 then
                  if bit = outcome then 1 else 0
                else
                  (if bit = 0 then 1
                   else (if outcome = 0 then 1 else -1) *
                     (if axis = 0 then 1 else Complex.I)) / (Real.sqrt 2 : ℂ)
            let eigenvector : Setting → BitString → BitString → ℂ :=
              fun s o b => ∏ j : Fin n, localEigenvector (s j) (o j) (b j)
            let readout : Operator → (BitString → ℂ) → ℝ :=
              fun A ψ => (∑ a : BitString, ∑ b : BitString, star (ψ a) * A a b * ψ b).re
            ∀ P : Operator, P.IsHermitian → P * P = P → P.rank = r →
              let ρ : Operator := fun a b => P a b / (r : ℂ)
              let Q : Operator := 1 - P
              let isTangent : Operator → Prop :=
                fun v => v.IsHermitian ∧ v.trace = 0 ∧ Q * v * Q = 0
              ∃ basis : Fin D → Operator,
                (∀ i, isTangent (basis i)) ∧
                (∀ i j, (basis i * basis j).trace.re = (if i = j then 1 else 0)) ∧
                (∀ v : Operator, isTangent v →
                  ∃ w : Fin D → ℝ, ∀ a b : BitString,
                    v a b = ∑ i : Fin D, (w i : ℂ) * basis i a b) ∧
                let settingFisher : Setting → Information := fun s i j =>
                  ∑ o : BitString,
                    let ψ := eigenvector s o
                    readout (basis i) ψ * readout (basis j) ψ / readout ρ ψ
                let fullFisher : Information := fun i j =>
                  (∑ s : Setting, settingFisher s i j) / (3 : ℝ) ^ n
                let sampledFisher : (Fin k → Setting) → Information := fun design i j =>
                  (∑ t : Fin k, settingFisher (design t) i j) / (k : ℝ)
                ∃ fullInverse : Information,
                  fullInverse * fullFisher = 1 ∧ fullFisher * fullInverse = 1 ∧
                  let succeeds : (Fin k → Setting) → Prop := fun design =>
                    ∃ sampledInverse : Information,
                      sampledInverse * sampledFisher design = 1 ∧
                      sampledFisher design * sampledInverse = 1 ∧
                      (1 - ε) * fullInverse.trace ≤ sampledInverse.trace ∧
                      sampledInverse.trace ≤ (1 + ε) * fullInverse.trace
                  (1 - δ) ≤
                    ((Finset.univ.filter succeeds).card : ℝ) /
                      (Fintype.card (Fin k → Setting) : ℝ)
