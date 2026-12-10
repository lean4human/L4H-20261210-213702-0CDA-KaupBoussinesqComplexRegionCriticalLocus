import Mathlib

def wishpool_target_prop : Prop := (
∀ c : Polynomial ℝ,
  c.Monic → c.natDegree = 6 →
  (∃ roots : Fin 6 → ℝ, Function.Injective roots ∧ ∀ i, c.eval (roots i) = 0) →
  let cComplex := c.map (algebraMap ℝ ℂ)
  let complexRegion : (Fin 4 → ℝ) → Prop := fun x => (x 0) ^ 2 - 4 * x 1 < 0
  let upperRoot : (Fin 4 → ℝ) → ℂ := fun x =>
    ⟨-(x 0) / 2, Real.sqrt (4 * x 1 - (x 0) ^ 2) / 2⟩
  let momentum : (Fin 4 → ℝ) → ℝ × ℝ := fun x =>
    let w := x 0
    let z := x 1
    let pW := x 2
    let pZ := x 3
    -- Horner reduction modulo X^2 + w * X + z, in the basis (X, 1).
    let step : ℝ × ℝ → ℝ → ℝ × ℝ := fun g a => (g.2 - w * g.1, a - z * g.1)
    let g5 := step (0, 1) (c.coeff 5)
    let g4 := step g5 (c.coeff 4)
    let g3 := step g4 (c.coeff 3)
    let g2 := step g3 (c.coeff 2)
    let g1 := step g2 (c.coeff 1)
    let g := step g1 (c.coeff 0)
    ((2 * pW * pZ + w * pZ ^ 2) / 2 + g.1,
      (-(pW ^ 2) - 2 * w * pW * pZ + (z - w ^ 2) * pZ ^ 2) / 2 - g.2)
  let critical : (Fin 4 → ℝ) → Prop := fun x =>
    ¬ Function.Surjective (fderiv ℝ momentum x)
  (∀ x, complexRegion x →
    let root := upperRoot x
    let d := cComplex.derivative.eval root
    let criticalF := root * d - cComplex.eval root
    (critical x ↔ x 2 = 0 ∧ x 3 = 0 ∧ d.im = 0 ∧ criticalF.im = 0) ∧
    (critical x → fderiv ℝ momentum x = 0 ∧ momentum x = (d.re, criticalF.re))) ∧
  (∀ E J : ℝ,
    let separation := Polynomial.C (E : ℂ) * Polynomial.X - Polynomial.C (J : ℂ) - cComplex
    (∃ x, complexRegion x ∧ critical x ∧ momentum x = (E, J)) ↔
      ∃ root : ℂ,
        0 < root.im ∧ separation.eval root = 0 ∧ separation.derivative.eval root = 0)

)
