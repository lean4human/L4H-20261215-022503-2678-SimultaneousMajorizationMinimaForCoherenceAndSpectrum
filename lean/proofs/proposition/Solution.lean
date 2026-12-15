import Target

open Matrix
open scoped BigOperators ComplexOrder

theorem e2678_rho {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hH : ρ.IsHermitian) (c : ℝ)
    (hc : ∀ i, hH.eigenvalues i = c) : ρ = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hc]
    · simp [hij]
  conv_lhs => rw [hH.spectral_theorem]
  rw [hdiag, map_smul, map_one]

theorem e2678_first {e : ℕ} (x : Fin (e + 1) → ℝ) (i : Fin (e + 1)) :
    x i ≤ AlvarezLosadaPortesiBosyk.decreasingRearrangement x 0 := by
  unfold AlvarezLosadaPortesiBosyk.decreasingRearrangement
  have hm := Tuple.monotone_sort (α := ℝᵒᵈ) x
  set σ := Tuple.sort (α := ℝᵒᵈ) x
  have h := hm (Fin.zero_le (σ.symm i))
  have h' : x (σ (σ.symm i)) ≤ x (σ 0) := h
  rw [Equiv.apply_symm_apply] at h'
  exact h'

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨d, hd, ρ, hρ, ν, ⟨⟨_, _, _, hub⟩, _⟩, hν, heig⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hρI := e2678_rho ρ hρ.1.isHermitian _ heig
  set p : Fin (e + 1) → ℝ := fun _ => 1 / ((e + 1 : ℕ) : ℝ) with hp
  set ψ : Fin (e + 1) → Fin (e + 1) → ℂ := fun j => Pi.single j 1 with hψ
  have hpos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
  have hdec : AlvarezLosadaPortesiBosyk.IsDecomposition ρ (e + 1) p ψ := by
    refine ⟨fun j => by positivity, ?_, ?_, ?_⟩
    · simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro j
      simp [hψ, Pi.single_apply]
    · rw [hρI]
      ext a b
      simp only [hp, hψ, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Pi.single_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
  set u : Fin (e + 1) → ℝ := fun i => ∑ j, p j *
    AlvarezLosadaPortesiBosyk.decreasingRearrangement (fun k => Complex.normSq (ψ j k)) i
    with hu
  have hmem : u ∈ AlvarezLosadaPortesiBosyk.coherenceSet ρ := ⟨e + 1, p, ψ, hdec, rfl⟩
  have hmaj := (hub u hmem).1 1 le_rfl (by simp)
  simp only [List.ofFn_succ, List.take_succ_cons, List.take_zero, List.sum_cons,
    List.sum_nil, add_zero] at hmaj
  rw [hν] at hmaj
  have hu0 : 1 ≤ u 0 := by
    have hsum : ∑ j : Fin (e + 1), p j = 1 := by
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hsum, hu]
    apply Finset.sum_le_sum
    intro j _
    have h1 := e2678_first (fun k => Complex.normSq (ψ j k)) j
    simp only [hψ, Pi.single_eq_same, map_one] at h1
    have hpj : 0 ≤ p j := by positivity
    nlinarith
  have hfirst := e2678_first u 0
  have hlt : 1 / ((e + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hpos]
    have : (2 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  linarith
