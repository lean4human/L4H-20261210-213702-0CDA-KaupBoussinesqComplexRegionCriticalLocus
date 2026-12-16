import Target

namespace KaupBoussinesq

open Polynomial Complex
open scoped Topology

abbrev Phase := Fin 4 → ℝ

noncomputable def root (x : Phase) : ℂ :=
  ⟨-(x 0)/2, Real.sqrt (4*x 1-(x 0)^2)/2⟩

noncomputable def reduced (c : Polynomial ℝ) (x : Phase) : ℝ × ℝ :=
  let step : ℝ × ℝ → ℝ → ℝ × ℝ := fun g a => (g.2 - x 0 * g.1, a - x 1 * g.1)
  let g5 := step (0,1) (c.coeff 5)
  let g4 := step g5 (c.coeff 4)
  let g3 := step g4 (c.coeff 3)
  let g2 := step g3 (c.coeff 2)
  let g1 := step g2 (c.coeff 1)
  step g1 (c.coeff 0)

noncomputable def momentum (c : Polynomial ℝ) (x : Phase) : ℝ × ℝ :=
  ((2*x 2*x 3+x 0*(x 3)^2)/2+(reduced c x).1,
    (-(x 2)^2-2*x 0*x 2*x 3+(x 1-(x 0)^2)*(x 3)^2)/2-(reduced c x).2)

noncomputable def momentumCoordinate (x : Phase) : ℂ :=
  (x 2 : ℂ) + ((x 0 : ℂ) + root x) * (x 3 : ℂ)

private theorem root_im_pos (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    0 < (root x).im := div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)

private theorem root_quadratic (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    root x ^ 2 + (x 0 : ℂ) * root x + (x 1 : ℂ) = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*x 1-(x 0)^2 by linarith)
  apply Complex.ext
  · simp [root, pow_two, Complex.mul_re]
    simp only [pow_two] at hs
    linear_combination -hs / 4
  · simp [root, pow_two, Complex.mul_im]
    ring

private theorem reduce_eval (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 6)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    (c.map (algebraMap ℝ ℂ)).eval (root x) =
      ((reduced c x).1 : ℂ)*root x + ((reduced c x).2 : ℂ) := by
  let r := root x
  let Cc := c.map (algebraMap ℝ ℂ)
  have hdeg : Cc.natDegree < 7 := by simp [Cc, hd]
  have h6 : c.coeff 6 = 1 := hd ▸ hm.coeff_natDegree
  have hstep (a b d : ℝ) :
      r * ((a : ℂ)*r + (b : ℂ)) + (d : ℂ) =
        ((b - x 0*a : ℝ) : ℂ)*r + ((d - x 1*a : ℝ) : ℂ) := by
    push_cast
    linear_combination (a : ℂ) * root_quadratic x hx
  change Cc.eval r = _
  rw [eval_eq_sum_range' hdeg]
  simp only [Cc, coeff_map, Finset.sum_range_succ, Finset.sum_range_zero, h6, map_one]
  simp only [RCLike.algebraMap_eq_ofReal]
  have hhorner :
      0 + (c.coeff 0 : ℂ) * r ^ (0 : ℕ) + (c.coeff 1 : ℂ) * r ^ (1 : ℕ) +
        (c.coeff 2 : ℂ) * r ^ (2 : ℕ) + (c.coeff 3 : ℂ) * r ^ (3 : ℕ) +
        (c.coeff 4 : ℂ) * r ^ (4 : ℕ) + (c.coeff 5 : ℂ) * r ^ (5 : ℕ) +
        1 * r ^ (6 : ℕ) =
      r*(r*(r*(r*(r*(r*(0*r+1)+c.coeff 5)+c.coeff 4)+c.coeff 3)+c.coeff 2)+
        c.coeff 1)+c.coeff 0 := by ring
  change
    0 + (c.coeff 0 : ℂ) * r ^ (0 : ℕ) + (c.coeff 1 : ℂ) * r ^ (1 : ℕ) +
      (c.coeff 2 : ℂ) * r ^ (2 : ℕ) + (c.coeff 3 : ℂ) * r ^ (3 : ℕ) +
      (c.coeff 4 : ℂ) * r ^ (4 : ℕ) + (c.coeff 5 : ℂ) * r ^ (5 : ℕ) +
      1 * r ^ (6 : ℕ) = _
  rw [hhorner]
  change _ = ((reduced c x).1 : ℂ)*r + ((reduced c x).2 : ℂ)
  have hinit : (0 : ℂ)*r+1 = ((0 : ℝ) : ℂ)*r + ((1 : ℝ) : ℂ) := by norm_cast
  rw [hinit, hstep, hstep, hstep, hstep, hstep, hstep]
  rfl

private theorem separation (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 6)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    ((momentum c x).1 : ℂ)*root x - ((momentum c x).2 : ℂ) =
      (c.map (algebraMap ℝ ℂ)).eval (root x) + (momentumCoordinate x)^2/2 := by
  rw [reduce_eval c hm hd x hx]
  unfold momentum momentumCoordinate
  push_cast
  linear_combination -((x 3 : ℂ)^2 / 2) * root_quadratic x hx

private theorem root_diff (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    DifferentiableAt ℝ root x := by
  have he : root = fun y : Phase =>
      ((-(y 0)/2 : ℝ) : ℂ) + ((Real.sqrt (4*y 1-(y 0)^2)/2 : ℝ) : ℂ)*I := by
    funext y
    apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im]
  rw [he]
  have hs : DifferentiableAt ℝ (fun y : Phase => Real.sqrt (4*y 1-(y 0)^2)) x := by
    apply DifferentiableAt.sqrt
    · fun_prop
    · linarith
  fun_prop

private theorem directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phase → F} {x : Phase} (hf : DifferentiableAt ℝ f x) (v : Phase) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem coord_line (x v : Phase) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => ((x+t • v) i : ℂ)) (v i : ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ => (x+t • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem remaining_in_region (x v : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ((x+t • v) 0)^2 - 4*(x+t • v) 1 < 0 := by
  have he : ContinuousAt (fun t : ℝ => ((x+t • v) 0)^2 - 4*(x+t • v) 1) 0 := by
    fun_prop
  apply he.eventually_lt continuousAt_const
  simpa using hx

private theorem root_derivative_relation (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) (v : Phase) :
    (2*root x + (x 0 : ℂ)) * fderiv ℝ root x v =
      -((v 0 : ℂ)*root x + (v 1 : ℂ)) := by
  have hR := directional (root_diff x hx) v
  have hW := coord_line x v 0
  have hZ := coord_line x v 1
  have h := ((hR.pow 2).add (hW.mul hR)).add hZ
  have he : (fun t : ℝ => root (x+t • v)^2 + ((x+t • v) 0 : ℂ)*root (x+t • v) +
      ((x+t • v) 1 : ℂ)) =ᶠ[𝓝 0] (fun _ => (0:ℂ)) :=
    (remaining_in_region x v hx).mono fun t ht => root_quadratic (x+t • v) ht
  have hz := h.congr_of_eventuallyEq he.symm
  have hzero := hz.deriv
  simp only [deriv_const, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
  linear_combination -hzero

private theorem momentum_derivative_relation (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 6)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) (v : Phase) :
    let R := fderiv ℝ root x v
    let D := fderiv ℝ (momentum c) x v
    let q := momentumCoordinate x
    ((D.1 : ℝ) : ℂ)*root x - (D.2 : ℂ) =
      ((c.map (algebraMap ℝ ℂ)).derivative.eval (root x) - ((momentum c x).1 : ℂ))*R +
      q*((v 2 : ℂ) + ((x 0 : ℂ)+root x)*(v 3 : ℂ) +
        ((v 0 : ℂ)+R)*(x 3 : ℂ)) := by
  dsimp only
  let Cc := c.map (algebraMap ℝ ℂ)
  let line (t : ℝ) := x+t • v
  have hmom : DifferentiableAt ℝ (momentum c) x := by
    unfold momentum reduced
    dsimp only
    fun_prop
  have hM := directional hmom v
  have hM₁ : HasDerivAt (fun t => (momentum c (line t)).1)
      (fderiv ℝ (momentum c) x v).1 0 := by
    simpa [line] using hM.hasFDerivAt.fst.hasDerivAt
  have hM₂ : HasDerivAt (fun t => (momentum c (line t)).2)
      (fderiv ℝ (momentum c) x v).2 0 := by
    simpa [line] using hM.hasFDerivAt.snd.hasDerivAt
  have hE := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hM₁
  have hJ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hM₂
  have hR := directional (root_diff x hx) v
  have hW := coord_line x v 0
  have hP := coord_line x v 2
  have hQ := coord_line x v 3
  have hq := hP.add ((hW.add hR).mul hQ)
  have hc := ((Cc.hasDerivAt (root x)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt_of_eq 0 hR (by simp)
  have hLeft := (hE.mul hR).sub hJ
  have hRight := hc.add ((hq.pow 2).div_const 2)
  have he : (fun t : ℝ => ((momentum c (line t)).1 : ℂ)*root (line t) -
      ((momentum c (line t)).2 : ℂ)) =ᶠ[𝓝 0]
      (fun t => Cc.eval (root (line t)) + (momentumCoordinate (line t))^2/2) :=
    (remaining_in_region x v hx).mono fun t ht => separation c hm hd (line t) ht
  have heq := (hLeft.congr_of_eventuallyEq he.symm).unique hRight
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, line, zero_smul, add_zero,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at heq
  have hc' :
      ((ContinuousLinearMap.toSpanSingleton ℂ (Cc.derivative.eval (root x))).restrictScalars ℝ)
          (fderiv ℝ root x v) =
        fderiv ℝ root x v * Cc.derivative.eval (root x) := by
    rfl
  rw [hc'] at heq
  unfold momentumCoordinate
  linear_combination heq

private theorem real_span (r : ℂ) (hi : r.im ≠ 0) (z : ℂ) :
    ∃ a b : ℝ, (a : ℂ)*r + (b : ℂ) = z := by
  refine ⟨z.im/r.im, z.re-(z.im/r.im)*r.re, ?_⟩
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im, hi]

private theorem real_pair_inj (r : ℂ) (hi : r.im ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ => (p.1 : ℂ)*r - (p.2 : ℂ)) := by
  intro p q h
  have he := congrArg Complex.im h
  simp [Complex.mul_im] at he
  have hp : p.1 = q.1 := he.resolve_right hi
  have hj := congrArg Complex.re h
  simp [Complex.mul_re, hp] at hj
  exact Prod.ext hp hj

private theorem momentum_zero (x : Phase) (hi : (root x).im ≠ 0) :
    momentumCoordinate x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have hz := congrArg Complex.im h
    simp [momentumCoordinate, Complex.mul_im] at hz
    have hp := hz.resolve_left hi
    exact ⟨by simpa [momentumCoordinate, hp] using congrArg Complex.re h, hp⟩
  · rintro ⟨hp,hq⟩
    simp [momentumCoordinate, hp, hq]

private theorem classify_rank (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 6)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    let d := (c.map (algebraMap ℝ ℂ)).derivative.eval (root x)
    let E := (momentum c x).1
    let T := fderiv ℝ (momentum c) x
    (¬ Function.Surjective T ↔ momentumCoordinate x = 0 ∧ d = (E : ℂ)) ∧
      (momentumCoordinate x = 0 ∧ d = (E : ℂ) → T = 0) := by
  dsimp only
  let r := root x
  let q := momentumCoordinate x
  let D := (c.map (algebraMap ℝ ℂ)).derivative.eval r - ((momentum c x).1 : ℂ)
  let T := fderiv ℝ (momentum c) x
  have hri : r.im ≠ 0 := (root_im_pos x hx).ne'
  have hA : 2*r + (x 0 : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    norm_num [Complex.mul_im] at hh
    exact hri hh
  have hdiff (v : Phase) := momentum_derivative_relation c hm hd x hx v
  have hbase (v : Phase) := root_derivative_relation x hx v
  have hzero (hq : q = 0) (hD : D = 0) : T = 0 := by
    ext v : 1
    apply real_pair_inj r hri
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = (0:ℂ)*r-0
    have he := hdiff v
    change _ = D * _ + q * _ at he
    simpa [hq,hD] using he
  have hsurj_q (hq : q ≠ 0) : Function.Surjective T := by
    intro y
    let z := (y.1 : ℂ)*r - (y.2 : ℂ)
    obtain ⟨a,b,hab⟩ := real_span ((x 0 : ℂ)+r) (by simpa using hri) (z/q)
    let v : Phase := ![0,0,b,a]
    have hroot0 : fderiv ℝ root x v = 0 := by
      have hh := hbase v
      change (2*r+(x 0 : ℂ))*fderiv ℝ root x v = -((0:ℂ)*r+0) at hh
      exact (mul_eq_zero.mp (by simpa using hh)).resolve_left hA
    refine ⟨v, real_pair_inj r hri ?_⟩
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = z
    have he := hdiff v
    change _ = D * fderiv ℝ root x v +
      q*((b : ℂ) + ((x 0 : ℂ)+r)*(a : ℂ) +
        ((0 : ℂ)+fderiv ℝ root x v)*(x 3 : ℂ)) at he
    rw [hroot0] at he
    simp only [zero_add, mul_zero, zero_mul, add_zero] at he
    have hab' : (b:ℂ) + ((x 0 : ℂ)+r)*(a:ℂ) = z/q := by
      rw [add_comm, mul_comm ((x 0 : ℂ)+r), hab]
    rw [hab', mul_div_cancel₀ _ hq] at he
    exact he
  have hsurj_D (hq : q = 0) (hD : D ≠ 0) : Function.Surjective T := by
    intro y
    let z := (y.1 : ℂ)*r - (y.2 : ℂ)
    let want := z/D
    obtain ⟨a,b,hab⟩ := real_span r hri (-(2*r+(x 0 : ℂ))*want)
    let v : Phase := ![a,b,0,0]
    have hroot : fderiv ℝ root x v = want := by
      have hh := hbase v
      change (2*r+(x 0 : ℂ))*fderiv ℝ root x v = -((a:ℂ)*r+(b:ℂ)) at hh
      rw [hab, neg_mul, neg_neg] at hh
      exact (mul_right_inj' hA).mp hh
    refine ⟨v, real_pair_inj r hri ?_⟩
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = z
    have he := hdiff v
    change _ = D * fderiv ℝ root x v + q * _ at he
    rw [hroot,hq,zero_mul,add_zero,mul_div_cancel₀ _ hD] at he
    exact he
  change (¬ Function.Surjective T ↔ q=0 ∧ _) ∧ (q=0 ∧ _ → T=0)
  refine ⟨⟨fun hc => ?_, fun h => ?_⟩, fun h => hzero h.1 (sub_eq_zero.mpr h.2)⟩
  · have hq : q=0 := by by_contra h; exact hc (hsurj_q h)
    have hD : D=0 := by by_contra h; exact hc (hsurj_D hq h)
    exact ⟨hq, sub_eq_zero.mp hD⟩
  · rw [hzero h.1 (sub_eq_zero.mpr h.2)]
    intro hs
    obtain ⟨v,hv⟩ := hs (1,0)
    have he := congrArg Prod.fst hv
    norm_num at he

theorem critical_points (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 6)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    let r := root x
    let d := (c.map (algebraMap ℝ ℂ)).derivative.eval r
    let j := r*d - (c.map (algebraMap ℝ ℂ)).eval r
    let T := fderiv ℝ (momentum c) x
    ((¬ Function.Surjective T) ↔ x 2 = 0 ∧ x 3 = 0 ∧ d.im = 0 ∧ j.im = 0) ∧
      ((¬ Function.Surjective T) → T = 0 ∧ momentum c x = (d.re,j.re)) := by
  dsimp only
  let r := root x
  let Cc := c.map (algebraMap ℝ ℂ)
  let d := Cc.derivative.eval r
  let j := r*d-Cc.eval r
  let T := fderiv ℝ (momentum c) x
  have hri : r.im ≠ 0 := (root_im_pos x hx).ne'
  obtain ⟨hc,hz⟩ := classify_rank c hm hd x hx
  have hsep := separation c hm hd x hx
  change ((momentum c x).1 : ℂ)*r-((momentum c x).2 : ℂ) =
    Cc.eval r + (momentumCoordinate x)^2/2 at hsep
  have himplies (h : ¬ Function.Surjective T) :
      d = ((momentum c x).1 : ℂ) ∧ j = ((momentum c x).2 : ℂ) := by
    obtain ⟨hq,he⟩ := hc.mp h
    change d = _ at he
    rw [hq] at hsep
    refine ⟨he, ?_⟩
    unfold j
    rw [he]
    linear_combination hsep
  change ((¬ Function.Surjective T) ↔ x 2 = 0 ∧ x 3 = 0 ∧ d.im = 0 ∧ j.im = 0) ∧
    ((¬ Function.Surjective T) → T = 0 ∧ momentum c x = (d.re,j.re))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨hp,hq⟩ := (momentum_zero x hri).mp (hc.mp h).1
    obtain ⟨he,hj⟩ := himplies h
    exact ⟨hp,hq,by rw [he]; simp,by rw [hj]; simp⟩
  · obtain ⟨hp,hq,hi,hji⟩ := h
    have hq0 := (momentum_zero x hri).mpr ⟨hp,hq⟩
    have he : (d.re : ℂ) = d := by apply Complex.ext <;> simp [hi]
    have hj : (j.re : ℂ) = j := by apply Complex.ext <;> simp [hji]
    rw [hq0] at hsep
    have v : momentum c x = (d.re,j.re) := by
      apply real_pair_inj r hri
      change ((momentum c x).1 : ℂ)*r-((momentum c x).2 : ℂ) =
        (d.re : ℂ)*r-(j.re : ℂ)
      rw [he,hj]
      unfold j
      linear_combination hsep
    exact hc.mpr ⟨hq0,by change d = _; rw [v]; exact he.symm⟩
  · obtain ⟨he,hj⟩ := himplies h
    exact ⟨hz (hc.mp h),Prod.ext (by rw [he]; simp) (by rw [hj]; simp)⟩

theorem critical_values (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 6) (E J : ℝ) :
    let Cc := c.map (algebraMap ℝ ℂ)
    let P := C (E : ℂ)*X-C (J : ℂ)-Cc
    (∃ x : Phase, (x 0)^2 - 4*x 1 < 0 ∧
      ¬ Function.Surjective (fderiv ℝ (momentum c) x) ∧ momentum c x = (E,J)) ↔
    ∃ r : ℂ, 0 < r.im ∧ P.eval r = 0 ∧ P.derivative.eval r = 0 := by
  dsimp only
  let Cc := c.map (algebraMap ℝ ℂ)
  let P : Polynomial ℂ := C (E : ℂ)*X-C (J : ℂ)-Cc
  have hP (r : ℂ) : P.eval r = (E : ℂ)*r-(J : ℂ)-Cc.eval r := by simp [P]
  have hP' (r : ℂ) : P.derivative.eval r = (E : ℂ)-Cc.derivative.eval r := by simp [P]
  change _ ↔ ∃ r : ℂ, 0 < r.im ∧ P.eval r = 0 ∧ P.derivative.eval r = 0
  constructor
  · rintro ⟨x,hx,hcrit,hmom⟩
    have hsep := separation c hm hd x hx
    have he := (classify_rank c hm hd x hx).1.mp hcrit
    have hp : momentumCoordinate x = 0 := he.1
    rw [hmom,hp] at hsep
    rw [hmom] at he
    refine ⟨root x,root_im_pos x hx,?_,?_⟩
    · rw [hP]
      linear_combination hsep
    · rw [hP',he.2]
      simp
  · rintro ⟨r,hri,he,hder⟩
    rw [hP] at he
    rw [hP'] at hder
    let x : Phase := ![-2*r.re,r.re^2+r.im^2,0,0]
    have hx : (x 0)^2 - 4*x 1 < 0 := by
      change (-2*r.re)^2-4*(r.re^2+r.im^2) < 0
      nlinarith [sq_pos_of_pos hri]
    have hR : root x = r := by
      apply Complex.ext
      · change -(-2*r.re)/2 = r.re
        ring
      · change Real.sqrt (4*(r.re^2+r.im^2)-(-2*r.re)^2)/2 = r.im
        rw [show 4*(r.re^2+r.im^2)-(-2*r.re)^2=(2*r.im)^2 by ring,
          Real.sqrt_sq (by positivity)]
        ring
    have hq : momentumCoordinate x = 0 :=
      (momentum_zero x (root_im_pos x hx).ne').mpr ⟨rfl,rfl⟩
    have hmom : momentum c x = (E,J) := by
      have hsep := separation c hm hd x hx
      rw [hq,hR] at hsep
      apply real_pair_inj r hri.ne'
      change ((momentum c x).1 : ℂ)*r-((momentum c x).2 : ℂ) = (E : ℂ)*r-(J : ℂ)
      linear_combination hsep-he
    refine ⟨x,hx,?_,hmom⟩
    apply (classify_rank c hm hd x hx).1.mpr
    refine ⟨hq,?_⟩
    rw [hmom,hR]
    exact (sub_eq_zero.mp hder).symm

end KaupBoussinesq
