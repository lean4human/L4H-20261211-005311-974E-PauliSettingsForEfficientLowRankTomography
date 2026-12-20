import Target

private lemma pow_three_div_two_ge :
    ∀ n : ℕ, 1 + (n : ℝ) / 2 + (n : ℝ) * ((n : ℝ) - 1) / 8 ≤ ((3 : ℝ) / 2) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 1 => by
      have ih := pow_three_div_two_ge n
      have hpow : ((3 : ℝ) / 2) ^ (n + 1) = ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ n := by
        rw [pow_succ']
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        cases n with
        | zero => norm_num
        | succ m =>
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast
          nlinarith
      push_cast
      nlinarith

private lemma real_log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma arithmetic_contra (A n : ℕ) (k : ℝ)
    (hA : 1 ≤ A) (hn : n = 16 * A + 100)
    (hk : k ≤ (A : ℝ) * ((n : ℝ) + 5))
    (hprob : (1 / 2 : ℝ) ≤ k * ((2 : ℝ) / 3) ^ n) : False := by
  have hpow_ge := pow_three_div_two_ge n
  have hprod : ((2 : ℝ) / 3) ^ n * ((3 : ℝ) / 2) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have h32_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ n := by positivity
  have hcontra : ((3 : ℝ) / 2) ^ n ≤ 2 * k := by
    have hmul := mul_le_mul_of_nonneg_right hprob (le_of_lt h32_pos)
    have hrhs : k * ((2 : ℝ) / 3) ^ n * ((3 : ℝ) / 2) ^ n = k := by
      rw [mul_assoc, hprod, mul_one]
    rw [hrhs] at hmul
    linarith
  have hn_eq : (n : ℝ) = 16 * (A : ℝ) + 100 := by exact_mod_cast hn
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  nlinarith

private lemma rank_proj_zero (n : ℕ) :
    let P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      Matrix.of fun a b => if a = 0 ∧ b = 0 then 1 else 0
    P.rank = 1 := by
  intro P
  let e0 : (Fin n → Fin 2) → ℂ := fun a => if a = 0 then 1 else 0
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e0] at h0
  have hmul : ∀ x : (Fin n → Fin 2) → ℂ, P.mulVec x = (x 0) • e0 := by
    intro x
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, P, Matrix.of_apply, e0]
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  have hrange : LinearMap.range P.mulVecLin = Submodule.span ℂ {e0} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, hmul x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))
    · rw [Submodule.span_le]
      rintro y rfl
      refine ⟨e0, ?_⟩
      rw [Matrix.mulVecLin_apply, hmul e0]
      simp [e0]
  rw [Matrix.rank, hrange, finrank_span_singleton he0]

private lemma card_no_two_settings (n : ℕ) :
    (Finset.univ.filter (fun s : Fin n → Fin 3 => ∀ j, s j ≠ 2)).card ≤ 2 ^ n := by
  let f : (Fin n → Fin 3) → (Fin n → Fin 2) :=
    fun s j => if h : (s j).val < 2 then ⟨(s j).val, h⟩ else 0
  have hinj : Set.InjOn f
      ((Finset.univ.filter (fun s : Fin n → Fin 3 => ∀ j, s j ≠ 2)) : Set (Fin n → Fin 3)) := by
    intro s hs t ht hst
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    funext j
    have hsj : (s j).val < 2 := by
      have h1 := (s j).isLt
      have h2 : (s j).val ≠ 2 := fun hv => hs j (Fin.ext hv)
      omega
    have htj : (t j).val < 2 := by
      have h1 := (t j).isLt
      have h2 : (t j).val ≠ 2 := fun hv => ht j (Fin.ext hv)
      omega
    have hval := congrArg Fin.val (congrFun hst j)
    simp only [f, hsj, htj, ↓reduceDIte] at hval
    exact Fin.ext hval
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

private lemma card_fixed_t_good (n k : ℕ) (t : Fin k) :
    (Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 => ∀ j, d t j ≠ 2)).card ≤
      2 ^ n * (3 ^ n) ^ (k - 1) := by
  let noTwo : Finset (Fin n → Fin 3) :=
    Finset.univ.filter (fun s : Fin n → Fin 3 => ∀ j, s j ≠ 2)
  let Rest := {u : Fin k // u ≠ t} → (Fin n → Fin 3)
  let target : Finset ((Fin n → Fin 3) × Rest) := noTwo ×ˢ (Finset.univ : Finset Rest)
  let g : (Fin k → Fin n → Fin 3) → (Fin n → Fin 3) × Rest :=
    fun d => (d t, fun u => d u.val)
  have hmaps : Set.MapsTo g
      ((Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 => ∀ j, d t j ≠ 2)) :
        Set (Fin k → Fin n → Fin 3))
      (target : Set ((Fin n → Fin 3) × Rest)) := by
    intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [Finset.mem_coe, target, Finset.mem_product, noTwo, Finset.mem_filter,
      Finset.mem_univ, true_and, g]
    exact ⟨hd, trivial⟩
  have hinj : Set.InjOn g
      ((Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 => ∀ j, d t j ≠ 2)) :
        Set (Fin k → Fin n → Fin 3)) := by
    intro d1 _ d2 _ h
    simp only [g, Prod.mk.injEq] at h
    funext u
    by_cases hu : u = t
    · subst hu; exact h.1
    · exact congrFun h.2 ⟨u, hu⟩
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  simp only [target, Finset.card_product, Finset.card_univ] at hle
  have hrest : Fintype.card Rest = (3 ^ n) ^ (k - 1) := by
    simp only [Rest, Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {u : Fin k // u ≠ t} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hsub]
  rw [hrest] at hle
  exact le_trans hle (Nat.mul_le_mul_right _ (card_no_two_settings n))

private lemma card_good_designs (n k : ℕ) :
    (Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 =>
      ∃ t : Fin k, ∀ j : Fin n, d t j ≠ 2)).card ≤
      k * (2 ^ n * (3 ^ n) ^ (k - 1)) := by
  have hsub :
      Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 =>
        ∃ t : Fin k, ∀ j : Fin n, d t j ≠ 2) ⊆
      Finset.univ.biUnion (fun t : Fin k =>
        Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 => ∀ j : Fin n, d t j ≠ 2)) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hd ⊢
    rcases hd with ⟨t, ht⟩
    exact ⟨t, ht⟩
  calc
    (Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 =>
        ∃ t : Fin k, ∀ j : Fin n, d t j ≠ 2)).card
      ≤ (Finset.univ.biUnion (fun t : Fin k =>
          Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 => ∀ j : Fin n, d t j ≠ 2))).card :=
        Finset.card_le_card hsub
    _ ≤ Finset.sum (Finset.univ : Finset (Fin k)) (fun t =>
          (Finset.univ.filter (fun d : Fin k → Fin n → Fin 3 => ∀ j : Fin n, d t j ≠ 2)).card) :=
        Finset.card_biUnion_le
    _ ≤ Finset.sum (Finset.univ : Finset (Fin k)) (fun _ => 2 ^ n * (3 ^ n) ^ (k - 1)) :=
        Finset.sum_le_sum (fun t _ => card_fixed_t_good n k t)
    _ = k * (2 ^ n * (3 ^ n) ^ (k - 1)) := by
        simp

private lemma prob_upper_bound_for_proj_zero
    (n k D : ℕ) (hn : 0 < n) (hk : 0 < k)
    (basis : Fin D → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hspan : ∀ v : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      (v.IsHermitian ∧ v.trace = 0 ∧
        (1 - Matrix.of (fun a b : Fin n → Fin 2 => if a = 0 ∧ b = 0 then (1 : ℂ) else 0)) * v *
        (1 - Matrix.of (fun a b : Fin n → Fin 2 => if a = 0 ∧ b = 0 then (1 : ℂ) else 0)) = 0) →
      ∃ w : Fin D → ℝ, ∀ a b : Fin n → Fin 2,
        v a b = Finset.sum Finset.univ fun i : Fin D => (w i : ℂ) * basis i a b)
    (succ : (Fin k → Fin n → Fin 3) → Prop) [DecidablePred succ]
    (hsucc_inv : ∀ design : Fin k → Fin n → Fin 3, succ design →
      ∃ sampledInverse : Matrix (Fin D) (Fin D) ℝ,
        let localEig : Fin 3 → Fin 2 → Fin 2 → ℂ :=
          fun axis outcome bit =>
            if axis = 2 then
              if bit = outcome then 1 else 0
            else
              (if bit = 0 then 1
               else (if outcome = 0 then 1 else -1) *
                 (if axis = 0 then 1 else Complex.I)) / (Real.sqrt 2 : ℂ)
        let eig : (Fin n → Fin 3) → (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ :=
          fun s o b => Finset.prod Finset.univ fun j : Fin n => localEig (s j) (o j) (b j)
        let rd : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ → ((Fin n → Fin 2) → ℂ) → ℝ :=
          fun A ψ => (Finset.sum Finset.univ fun a =>
            Finset.sum Finset.univ fun b => star (ψ a) * A a b * ψ b).re
        let rho : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
          fun a b => (if a = 0 ∧ b = 0 then (1 : ℂ) else 0) / ((1 : ℕ) : ℂ)
        let sFisher : (Fin n → Fin 3) → Matrix (Fin D) (Fin D) ℝ := fun s i j =>
          Finset.sum Finset.univ fun o : Fin n → Fin 2 =>
            let ψ := eig s o
            rd (basis i) ψ * rd (basis j) ψ / rd rho ψ
        let sampFisher : Matrix (Fin D) (Fin D) ℝ := fun i j =>
          (Finset.sum Finset.univ fun t : Fin k => sFisher (design t) i j) / (k : ℝ)
        sampledInverse * sampFisher = 1)
    (hprob : (1 - (1 / 2 : ℝ)) ≤
      ((Finset.univ.filter succ).card : ℝ) /
        (Fintype.card (Fin k → Fin n → Fin 3) : ℝ)) :
    (1 / 2 : ℝ) ≤ (k : ℝ) * ((2 : ℝ) / 3) ^ n := by
  let P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    Matrix.of fun a b => if a = 0 ∧ b = 0 then 1 else 0
  let ones : Fin n → Fin 2 := fun _ => 1
  have h01 : (0 : Fin n → Fin 2) ≠ ones := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp [ones] at h0
  let v : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    Matrix.of fun a b => if (a = 0 ∧ b = ones) ∨ (a = ones ∧ b = 0) then 1 else 0
  have hv_herm : v.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, v, Matrix.of_apply]
    by_cases h1 : (b = 0 ∧ a = ones) ∨ (b = ones ∧ a = 0)
    · have h2 : (a = 0 ∧ b = ones) ∨ (a = ones ∧ b = 0) := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp [h1, h2]
    · have h2 : ¬ ((a = 0 ∧ b = ones) ∨ (a = ones ∧ b = 0)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 (Or.inr ⟨rfl, rfl⟩)
        · exact h1 (Or.inl ⟨rfl, rfl⟩)
      simp [h1, h2]
  have hv_trace : v.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, v, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro a _
    have hne : ¬ ((a = 0 ∧ a = ones) ∨ (a = ones ∧ a = 0)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h01 (h1.symm.trans h2)
      · exact h01 (h2.symm.trans h1)
    simp [hne]
  have hv_Q : (1 - P) * v * (1 - P) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
      P, v, Matrix.of_apply]
    have hQ : ∀ x y : Fin n → Fin 2,
        ((if x = y then (1 : ℂ) else 0) - if x = 0 ∧ y = 0 then 1 else 0) =
          if x = y ∧ x ≠ 0 then 1 else 0 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x = 0 <;> simp [hx]
      · by_cases hx : x = 0
        · subst hx
          have hy : y ≠ 0 := fun h => hxy h.symm
          simp [hy, hxy]
        · simp [hxy, hx]
    simp_rw [hQ]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hcb : c = b ∧ c ≠ 0
    · rcases hcb with ⟨rfl, hc0⟩
      simp [hc0]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hax : a = x ∧ a ≠ 0
      · rcases hax with ⟨rfl, ha0⟩
        have hvc : ¬ ((a = 0 ∧ c = ones) ∨ (a = ones ∧ c = 0)) := by
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact ha0 h1
          · exact hc0 h2
        simp [ha0]
      · simp [hax]
    · simp [hcb]
  rcases hspan v ⟨hv_herm, hv_trace, hv_Q⟩ with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hval := hw 0 ones
    simp [v, Matrix.of_apply, hw0] at hval
  let localEig : Fin 3 → Fin 2 → Fin 2 → ℂ :=
    fun axis outcome bit =>
      if axis = 2 then
        if bit = outcome then 1 else 0
      else
        (if bit = 0 then 1
         else (if outcome = 0 then 1 else -1) *
           (if axis = 0 then 1 else Complex.I)) / (Real.sqrt 2 : ℂ)
  let eig : (Fin n → Fin 3) → (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ :=
    fun s o b => Finset.prod Finset.univ fun j : Fin n => localEig (s j) (o j) (b j)
  let rd : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ → ((Fin n → Fin 2) → ℂ) → ℝ :=
    fun A ψ => (Finset.sum Finset.univ fun a =>
      Finset.sum Finset.univ fun b => star (ψ a) * A a b * ψ b).re
  let rho : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun a b => (if a = 0 ∧ b = 0 then (1 : ℂ) else 0) / ((1 : ℕ) : ℂ)
  let sFisher : (Fin n → Fin 3) → Matrix (Fin D) (Fin D) ℝ := fun s i j =>
    Finset.sum Finset.univ fun o : Fin n → Fin 2 =>
      let ψ := eig s o
      rd (basis i) ψ * rd (basis j) ψ / rd rho ψ
  let sampFisher : (Fin k → Fin n → Fin 3) → Matrix (Fin D) (Fin D) ℝ := fun design i j =>
    (Finset.sum Finset.univ fun t : Fin k => sFisher (design t) i j) / (k : ℝ)
  have hbad_fails : ∀ design : Fin k → Fin n → Fin 3,
      (∀ t : Fin k, ∃ j : Fin n, design t j = 2) →
      ¬ succ design := by
    intro design hbad hsd
    rcases hsucc_inv design hsd with ⟨sampledInverse, hinv⟩
    have hMw : (sampFisher design).mulVec w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, sampFisher]
      have hdiv : (Finset.sum Finset.univ fun j : Fin D =>
          ((Finset.sum Finset.univ fun t : Fin k => sFisher (design t) i j) / (k : ℝ)) * w j) =
          (Finset.sum Finset.univ fun j : Fin D =>
            (Finset.sum Finset.univ fun t : Fin k => sFisher (design t) i j) * w j) / (k : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hdiv, div_eq_zero_iff]
      left
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      simp only [sFisher]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro o _
      rcases hbad t with ⟨j0, hj0⟩
      let ψ := eig (design t) o
      have hψ_zero : ψ 0 = 0 ∨ ψ ones = 0 := by
        by_cases ho : o j0 = 0
        · right
          dsimp only [ψ, eig, localEig]
          apply Finset.prod_eq_zero (Finset.mem_univ j0)
          simp [hj0, ho, ones]
        · left
          dsimp only [ψ, eig, localEig]
          apply Finset.prod_eq_zero (Finset.mem_univ j0)
          have hne : (0 : Fin 2) ≠ o j0 := fun h => ho h.symm
          simp [hj0, hne]
      have hread_v : (Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
          Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
            star (ψ a) * v a b * ψ b) = 0 := by
        have hsum : (Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
            Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
              star (ψ a) * v a b * ψ b) =
            star (ψ 0) * ψ ones + star (ψ ones) * ψ 0 := by
          rw [Finset.sum_eq_add (0 : Fin n → Fin 2) ones h01]
          · congr 1
            · rw [Finset.sum_eq_single ones]
              · simp [v, Matrix.of_apply]
              · intro b _ hb
                simp [v, Matrix.of_apply, hb, h01]
              · intro h; exact absurd (Finset.mem_univ ones) h
            · rw [Finset.sum_eq_single (0 : Fin n → Fin 2)]
              · simp [v, Matrix.of_apply]
              · intro b _ hb
                simp [v, Matrix.of_apply, hb, h01.symm]
              · intro h; exact absurd (Finset.mem_univ 0) h
          · intro a _ ⟨ha0, ha1⟩
            apply Finset.sum_eq_zero
            intro b _
            have hne : ¬ ((a = 0 ∧ b = ones) ∨ (a = ones ∧ b = 0)) := by
              rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact ha0 h1
              · exact ha1 h1
            simp [v, Matrix.of_apply, hne]
          · intro h; exact absurd (Finset.mem_univ 0) h
          · intro h; exact absurd (Finset.mem_univ ones) h
        rw [hsum]
        rcases hψ_zero with hψ0 | hψ1
        · simp [hψ0]
        · simp [hψ1]
      have hlin : (Finset.sum Finset.univ fun j : Fin D => rd (basis j) ψ * w j) = 0 := by
        have hcomplex :
            (Finset.sum Finset.univ fun j : Fin D =>
              (w j : ℂ) * (Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
                Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
                  star (ψ a) * basis j a b * ψ b)) = 0 := by
          calc
            (Finset.sum Finset.univ fun j : Fin D =>
              (w j : ℂ) * (Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
                Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
                  star (ψ a) * basis j a b * ψ b))
              = Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
                  Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
                    star (ψ a) * (Finset.sum Finset.univ fun j : Fin D => (w j : ℂ) * basis j a b) * ψ b := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro a _
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro b _
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
            _ = Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
                  Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
                    star (ψ a) * v a b * ψ b := by
                  apply Finset.sum_congr rfl
                  intro a _
                  apply Finset.sum_congr rfl
                  intro b _
                  rw [← hw a b]
            _ = 0 := hread_v
        have hre := congrArg Complex.re hcomplex
        rw [Complex.zero_re, Complex.re_sum] at hre
        have hterm : ∀ j : Fin D,
            ((w j : ℂ) * (Finset.sum Finset.univ fun a : Fin n → Fin 2 =>
              Finset.sum Finset.univ fun b : Fin n → Fin 2 =>
                star (ψ a) * basis j a b * ψ b)).re = rd (basis j) ψ * w j := by
          intro j
          rw [Complex.re_ofReal_mul]
          dsimp only [rd]
          ring
        simp only [hterm] at hre
        exact hre
      have hfactor :
          (Finset.sum Finset.univ fun j : Fin D =>
            (rd (basis i) ψ * rd (basis j) ψ / rd rho ψ) * w j) =
          (rd (basis i) ψ / rd rho ψ) *
            (Finset.sum Finset.univ fun j : Fin D => rd (basis j) ψ * w j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hfactor, hlin, mul_zero]
    have hw0 : w = 0 := by
      calc
        w = (1 : Matrix (Fin D) (Fin D) ℝ).mulVec w := (Matrix.one_mulVec w).symm
        _ = (sampledInverse * sampFisher design).mulVec w := by rw [hinv]
        _ = sampledInverse.mulVec ((sampFisher design).mulVec w) :=
            (Matrix.mulVec_mulVec w sampledInverse (sampFisher design)).symm
        _ = sampledInverse.mulVec 0 := by rw [hMw]
        _ = 0 := Matrix.mulVec_zero sampledInverse
    exact hw_ne hw0
  have hfilter_sub :
      Finset.univ.filter succ ⊆
      Finset.univ.filter (fun design : Fin k → Fin n → Fin 3 =>
        ∃ t : Fin k, ∀ j : Fin n, design t j ≠ 2) := by
    intro design hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    by_contra hnot
    push Not at hnot
    exact hbad_fails design hnot hd
  have hcard_le : ((Finset.univ.filter succ).card : ℝ) ≤
      (k : ℝ) * (2 ^ n : ℝ) * ((3 ^ n : ℝ) ^ (k - 1)) := by
    have h1 := le_trans (Finset.card_le_card hfilter_sub) (card_good_designs n k)
    have h2 : ((k * (2 ^ n * (3 ^ n) ^ (k - 1)) : ℕ) : ℝ) =
        (k : ℝ) * (2 ^ n : ℝ) * ((3 ^ n : ℝ) ^ (k - 1)) := by
      push_cast; ring
    rw [← h2]
    exact Nat.cast_le.mpr h1
  have htot : (Fintype.card (Fin k → Fin n → Fin 3) : ℝ) = (3 ^ n : ℝ) ^ k := by
    simp [Fintype.card_fin]
  have htot_pos : (0 : ℝ) < (3 ^ n : ℝ) ^ k := by positivity
  have hprob' : (1 / 2 : ℝ) ≤ ((Finset.univ.filter succ).card : ℝ) / ((3 ^ n : ℝ) ^ k) := by
    rw [← htot]
    have hhalf : (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [← hhalf]
    exact hprob
  have h1 := le_trans hprob' (div_le_div_of_nonneg_right hcard_le (le_of_lt htot_pos))
  have hsimp :
      ((k : ℝ) * (2 ^ n : ℝ) * ((3 ^ n : ℝ) ^ (k - 1))) / ((3 ^ n : ℝ) ^ k) =
        (k : ℝ) * ((2 : ℝ) / 3) ^ n := by
    have hk1 : k = (k - 1) + 1 := by omega
    have h3ne : (3 ^ n : ℝ) ≠ 0 := by positivity
    have h3k : (3 ^ n : ℝ) ^ k = (3 ^ n : ℝ) ^ (k - 1) * (3 ^ n : ℝ) := by
      conv_lhs => rw [hk1, pow_succ]
    rw [h3k, div_pow]
    field_simp
  rwa [hsimp] at h1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro hmain
  rcases hmain (1 / 2) (by norm_num) (by norm_num) with ⟨C, hCpos, hC⟩
  let A : ℕ := Nat.ceil (2 * C) + 1
  let n : ℕ := 16 * A + 100
  have hn_pos : 0 < n := by omega
  let d : ℕ := 2 ^ n
  let D : ℕ := 2 * 1 * d - 1 ^ 2 - 1
  have hd_gt1 : 1 < d := by
    dsimp only [d]
    exact one_lt_pow₀ (by norm_num) (by omega)
  let k : ℕ := Nat.ceil (C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2))) + 1
  have hk_pos : 0 < k := by omega
  have hk_ge : C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2)) ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil (C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2)))
    have h2 : (Nat.ceil (C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2))) : ℝ) ≤ (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    exact le_trans h1 h2
  let P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    Matrix.of fun a b => if a = 0 ∧ b = 0 then 1 else 0
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  have hP_idem : P * P = P := by
    ext a b
    simp only [Matrix.mul_apply, P, Matrix.of_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hP_rank : P.rank = 1 := rank_proj_zero n
  have hspec := hC (1 / 2) (by norm_num) (by norm_num) n 1 k
    (by omega) hd_gt1 hk_pos hk_ge P hP_herm hP_idem hP_rank
  rcases hspec with ⟨basis, _, _, hspan, fullInverse, _, _, hprob⟩
  have hprob_ub : (1 / 2 : ℝ) ≤ (k : ℝ) * ((2 : ℝ) / 3) ^ n :=
    prob_upper_bound_for_proj_zero n k D hn_pos hk_pos basis hspan _
      (fun design hd => by rcases hd with ⟨si, hsi, _, _, _⟩; exact ⟨si, hsi⟩) hprob
  have hlog_ub : Real.log (2 * (D : ℝ) / (1 / 2)) ≤ (n : ℝ) + 3 := by
    have hD_pos : 0 < D := by
      dsimp only [D, d]
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hD_le : 2 * (D : ℝ) / (1 / 2) ≤ (2 : ℝ) ^ (n + 3) := by
      have hnat : 4 * D ≤ 2 ^ (n + 3) := by
        dsimp only [D, d]
        have hpow : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [pow_add]; ring
        omega
      have hreal : (4 * D : ℝ) ≤ ((2 ^ (n + 3) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith
    have harg_pos : (0 : ℝ) < 2 * (D : ℝ) / (1 / 2) := by positivity
    calc
      Real.log (2 * (D : ℝ) / (1 / 2))
        ≤ Real.log ((2 : ℝ) ^ (n + 3)) := Real.log_le_log harg_pos hD_le
      _ = ((n + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 3)
      _ ≤ ((n + 3 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left real_log_two_le_one (Nat.cast_nonneg _)
      _ = (n : ℝ) + 3 := by push_cast; ring
  have hk_ub : (k : ℝ) ≤ (A : ℝ) * ((n : ℝ) + 5) := by
    have h2C : 2 * C ≤ (A : ℝ) := by
      have h1 := Nat.le_ceil (2 * C)
      have h2 : (Nat.ceil (2 * C) : ℝ) ≤ (A : ℝ) := by
        dsimp only [A]; push_cast; linarith
      exact le_trans h1 h2
    have harg_le : C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2)) ≤
        (A : ℝ) * ((n : ℝ) + 3) := by
      have hC2 : C * ((1 : ℕ) + 1 : ℝ) = 2 * C := by push_cast; ring
      rw [hC2]
      have hnonneg : (0 : ℝ) ≤ 2 * C := by linarith
      calc
        2 * C * Real.log (2 * (D : ℝ) / (1 / 2))
          ≤ 2 * C * ((n : ℝ) + 3) := mul_le_mul_of_nonneg_left hlog_ub hnonneg
        _ ≤ (A : ℝ) * ((n : ℝ) + 3) := mul_le_mul_of_nonneg_right h2C (by positivity)
    have hceil_lt : (Nat.ceil (C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2))) : ℝ) <
        (A : ℝ) * ((n : ℝ) + 3) + 1 := by
      by_cases hneg : C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2)) ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hneg]
        push_cast
        have hApos : (1 : ℝ) ≤ (A : ℝ) := by
          dsimp only [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * C))]
        positivity
      · push Not at hneg
        have hlt := Nat.ceil_lt_add_one (le_of_lt hneg)
        linarith
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by
      dsimp only [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * C))]
    have hk_eq : (k : ℝ) =
        (Nat.ceil (C * ((1 : ℕ) + 1 : ℝ) * Real.log (2 * (D : ℝ) / (1 / 2))) : ℝ) + 1 := by
      dsimp only [k]; push_cast; rfl
    linarith
  exact arithmetic_contra A n (k : ℝ) (by omega) rfl hk_ub hprob_ub
