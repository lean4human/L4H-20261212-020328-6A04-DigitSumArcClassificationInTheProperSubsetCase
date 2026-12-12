import Target

/-
The digit-closure and cofiniteness lemmas are adapted from The Omega Institute's
TruReTuring library under Apache-2.0. They use the local digit-sum definition and
are combined with a period argument and a finite bound for this proposition.
https://github.com/the-omega-institute/trureturing/blob/5019e7e5695ef13d81ffb7db68657ad7f7da11a9/D5/S3/Arith/Density/PhunphayapNoppakaewPongsriiamDigitSumArcs.lean
The Apache 2.0 license is reproduced in docs/licenses/trureturing-Apache-2.0.txt.
-/

private theorem DigitClassification.cycle (b n : ℕ) (hn : 0 < n) :
    ∃ j k : ℕ, j < k ∧ k ≤ n ∧ b ^ j ≡ b ^ k [MOD n] := by
  let residue : Fin (n + 1) → Fin n := fun i =>
    ⟨b ^ i.val % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt residue (by simp)
  have hval := congrArg Fin.val heq
  change b ^ i.val ≡ b ^ j.val [MOD n] at hval
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i.val, j.val, h, by omega, hval⟩
  · exact ⟨j.val, i.val, h, by omega, hval.symm⟩

private theorem DigitClassification.advance {b n j k : ℕ} (hjk : j ≤ k)
    (hmod : b ^ j ≡ b ^ k [MOD n]) {e : ℕ} (he : j ≤ e) :
    b ^ e ≡ b ^ (e + (k - j)) [MOD n] := by
  have he₁ : j + (e - j) = e := by omega
  have he₂ : k + (e - j) = e + (k - j) := by omega
  simpa only [← pow_add, he₁, he₂] using hmod.mul_right (b ^ (e - j))

private theorem DigitClassification.delay {b n j k e : ℕ} (hjk : j < k)
    (hmod : b ^ j ≡ b ^ k [MOD n]) (he : j ≤ e) (t : ℕ) :
    b ^ e ≡ b ^ (e + t * (k - j)) [MOD n] := by
  induction t with
  | zero => simpa using Nat.ModEq.refl (b ^ e)
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (DigitClassification.advance hjk.le hmod (by omega))

private theorem DigitClassification.sum_concat {b : ℕ} (hb : 1 < b) (r U V : ℕ)
    (hU : 0 < U) (hV : V < b ^ r) :
    (Nat.digits b (b ^ r * U + V)).sum = (Nat.digits b U).sum + (Nat.digits b V).sum := by
  have hlen := (Nat.digits_length_le_iff hb V).mpr hV
  have h := congrArg List.sum (Nat.digits_append_zeroes_append_digits
    (b := b) (n := V) (m := U) (k := r - (Nat.digits b V).length) hb hU)
  rw [Nat.add_sub_of_le hlen] at h
  simpa [List.sum_append, List.sum_replicate, add_comm] using h.symm

private theorem DigitClassification.expand (b : ℕ) (digits : List ℕ) :
    ∃ exps : List ℕ, exps.length = digits.sum ∧
      (exps.map (b ^ ·)).sum = Nat.ofDigits b digits := by
  induction digits with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a digits ih =>
    obtain ⟨exp, hlen, hsum⟩ := ih
    refine ⟨List.replicate a 0 ++ exp.map Nat.succ, by simp [hlen], ?_⟩
    simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, mul_one, List.map_map, Nat.ofDigits_cons]
    have hscaled (l : List ℕ) :
        (l.map (fun x => b ^ x.succ)).sum = b * (l.map (b ^ ·)).sum := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
        rw [pow_succ']
    change a + (exp.map (fun x => b ^ x.succ)).sum = _
    rw [hscaled, hsum]

private theorem DigitClassification.sum_mod {n : ℕ} {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x, f x ≡ g x [MOD n]) : (l.map f).sum ≡ (l.map g).sum [MOD n] := by
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons] using (h a).add ih

private theorem DigitClassification.realize {b n j k : ℕ} (hb : 1 < b) (hjk : j < k)
    (hk : k ≤ n) (hmod : b ^ j ≡ b ^ k [MOD n]) (exps : List ℕ) :
    ∃ W : ℕ, (Nat.digits b W).sum = exps.length ∧
      W ≡ b ^ n * (exps.map (b ^ ·)).sum [MOD n] := by
  induction exps with
  | nil => exact ⟨0, by simp, by simpa using Nat.ModEq.refl (n := n) 0⟩
  | cons e exps ih =>
    obtain ⟨W, hWdigits, hW⟩ := ih
    let len := (Nat.digits b W).length
    let p := k - j
    let shift := n + e + len * p
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hlarge : len ≤ shift := by
      have hmul := Nat.mul_le_mul_left len hp
      simp only [Nat.mul_one] at hmul
      dsimp only [shift]
      omega
    have hfit := (Nat.digits_length_le_iff hb W).mp hlarge
    have hperiod := DigitClassification.delay hjk hmod (e := n + e) (by omega) len
    have hterm : b ^ shift ≡ b ^ n * b ^ e [MOD n] := by
      simpa only [shift, p, pow_add b n e] using hperiod.symm
    refine ⟨b ^ shift + W, ?_, ?_⟩
    · have hconcat := DigitClassification.sum_concat hb shift 1 W (by decide) hfit
      simpa [Nat.digits_of_lt b 1 (by decide) hb,
        hWdigits, Nat.add_comm] using hconcat
    · simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using hterm.add hW


private abbrev DigitClassification.digitSum (b x : ℕ) : ℕ := (Nat.digits b x).sum

private def DigitClassification.Out (b n : ℕ) : Set ℕ :=
  {u | 0 < u ∧ ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ (Nat.digits b N).sum = u}

private theorem DigitClassification.concat {b : ℕ} (hb : 2 ≤ b) (r U V : ℕ)
    (hV : V < b ^ r) :
    DigitClassification.digitSum b (b ^ r * U + V) =
      DigitClassification.digitSum b U + DigitClassification.digitSum b V := by
  by_cases hU : U = 0
  · simp [hU, DigitClassification.digitSum]
  · exact DigitClassification.sum_concat (by omega) r U V (by omega) hV

private theorem DigitClassification.sum_step {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    DigitClassification.digitSum b x = x % b + DigitClassification.digitSum b (x / b) := by
  by_cases hx : x = 0
  · simp [hx, DigitClassification.digitSum]
  · simpa [DigitClassification.digitSum] using congrArg List.sum (Nat.digits_def' (by omega : 1 < b)
      (Nat.pos_of_ne_zero hx))

private theorem DigitClassification.sum_cons {b : ℕ} (hb : 2 ≤ b) (q r : ℕ) (hr : r < b) :
    DigitClassification.digitSum b (b * q + r) = r + DigitClassification.digitSum b q := by
  rw [DigitClassification.sum_step hb]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega : 0 < b),
    Nat.div_eq_of_lt hr]

private theorem DigitClassification.sum_pos {b x : ℕ} (hx : 0 < x) : 0 < DigitClassification.digitSum b x := by
  have hne : Nat.digits b x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast := Nat.getLast_digit_ne_zero b (by omega : x ≠ 0)
  have hmem := List.getLast_mem hne
  have hle := List.single_le_sum (fun y _ => Nat.zero_le y) _ hmem
  change 0 < (Nat.digits b x).sum
  omega

private theorem DigitClassification.sum_congr {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    x ≡ DigitClassification.digitSum b x [MOD b - 1] := by
  have h := Nat.ofDigits_modEq' b 1 (b - 1)
    (Nat.modEq_sub (by omega : 1 ≤ b)) (Nat.digits b x)
  simpa [Nat.ofDigits_digits, Nat.ofDigits_one, DigitClassification.digitSum] using h

private theorem DigitClassification.sum_complement {b : ℕ} (hb : 2 ≤ b) (L m : ℕ) (hm : m < b ^ L) :
    DigitClassification.digitSum b (b ^ L - 1 - m) + DigitClassification.digitSum b m = (b - 1) * L := by
  induction L generalizing m with
  | zero =>
      have : m = 0 := Nat.lt_one_iff.mp hm
      simp [this, DigitClassification.digitSum]
  | succ L ih =>
      have hp : 0 < b ^ L := pow_pos (by omega) _
      have hq : m / b < b ^ L := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
        simpa [pow_succ] using hm
      have hr := Nat.mod_lt m (by omega : 0 < b)
      have hdiv := Nat.mod_add_div m b
      have he : b ^ (L + 1) - 1 - m =
          b * (b ^ L - 1 - m / b) + (b - 1 - m % b) := by
        rw [pow_succ]
        have hsub := Nat.sub_add_cancel (show m / b ≤ b ^ L - 1 by omega)
        have hsub2 := Nat.sub_add_cancel (show m % b ≤ b - 1 by omega)
        have hsub3 := Nat.sub_add_cancel (show 1 ≤ b ^ L by omega)
        have hsub4 := Nat.sub_add_cancel (show 1 ≤ b by omega)
        have hmul := congrArg (fun t : ℕ => b * t)
          (show b ^ L - 1 - m / b + m / b + 1 = b ^ L by omega)
        simp only [mul_add, mul_one] at hmul
        have ht : b * (b ^ L - 1 - m / b) + (b - 1 - m % b) + m + 1 = b ^ L * b := by
          nlinarith
        omega
      rw [he, DigitClassification.sum_cons hb _ _ (by omega), DigitClassification.sum_step hb m]
      have hi := ih (m / b) hq
      rw [Nat.mul_succ]
      omega

private theorem DigitClassification.sum_multiple_complement {b n L : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hL : n < b ^ L) : DigitClassification.digitSum b (n * (b ^ L - 1)) = (b - 1) * L := by
  have hp : 0 < b ^ L := pow_pos (by omega) _
  have he : n * (b ^ L - 1) = b ^ L * (n - 1) + (b ^ L - 1 - (n - 1)) := by
    have hsub := Nat.sub_add_cancel (show 1 ≤ b ^ L by omega)
    have hsubn := Nat.sub_add_cancel hn
    have hs := Nat.sub_add_cancel (show n - 1 ≤ b ^ L - 1 by omega)
    nlinarith
  rw [he, DigitClassification.concat hb _ _ _ (by omega)]
  have h := DigitClassification.sum_complement hb L (n - 1) (by omega)
  omega



private theorem DigitClassification.out_add {b n u v : ℕ} (hb : 2 ≤ b) (hu : u ∈ DigitClassification.Out b n) (hv : v ∈ DigitClassification.Out b n) :
    u + v ∈ DigitClassification.Out b n := by
  obtain ⟨hu0, U, hU0, hUn, rfl⟩ := hu
  obtain ⟨hv0, V, hV0, hVn, rfl⟩ := hv
  let r := (Nat.digits b V).length
  refine ⟨by omega, V + b ^ r * U, by positivity,
    dvd_add hVn (dvd_mul_of_dvd_right hUn _), ?_⟩
  change DigitClassification.digitSum b (V + b ^ r * U) = DigitClassification.digitSum b U + DigitClassification.digitSum b V
  rw [Nat.add_comm V]
  exact DigitClassification.concat hb r U V
    ((Nat.digits_length_le_iff (by omega : 1 < b) V).mp (le_refl _))

private theorem DigitClassification.out_self {b n : ℕ} (hn : 1 ≤ n) : DigitClassification.digitSum b n ∈ DigitClassification.Out b n :=
  ⟨DigitClassification.sum_pos (by omega), n, by omega, dvd_refl _, rfl⟩

private theorem DigitClassification.out_dvd {b n u : ℕ} (hb : 2 ≤ b) (hu : u ∈ DigitClassification.Out b n) :
    Nat.gcd (b - 1) n ∣ u := by
  obtain ⟨_, N, _, hnN, rfl⟩ := hu
  exact ((DigitClassification.sum_congr hb N).dvd_iff (Nat.gcd_dvd_left _ _)).mp
    ((Nat.gcd_dvd_right _ _).trans hnN)

private theorem DigitClassification.out_complement {b n L : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hL : n < b ^ L) : (b - 1) * L ∈ DigitClassification.Out b n := by
  have hpos : 0 < n * (b ^ L - 1) := by
    apply Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, n * (b ^ L - 1), hpos, dvd_mul_right _ _, DigitClassification.sum_multiple_complement hb hn hL⟩
  rw [← DigitClassification.sum_multiple_complement hb hn hL]
  exact DigitClassification.sum_pos hpos

private theorem DigitClassification.out_setGcd {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    Nat.setGcd (DigitClassification.Out b n) = Nat.gcd (b - 1) n := by
  apply Nat.dvd_antisymm
  · let L := (Nat.digits b n).length
    have hL : n < b ^ L :=
      (Nat.digits_length_le_iff (by omega : 1 < b) n).mp (le_refl _)
    have hLp : n < b ^ (L + 1) := lt_of_lt_of_le hL
      (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : L ≤ L + 1))
    have h0 := Nat.setGcd_dvd_of_mem (DigitClassification.out_complement hb hn hL)
    have h1 := Nat.setGcd_dvd_of_mem (DigitClassification.out_complement hb hn hLp)
    have hc : Nat.setGcd (DigitClassification.Out b n) ∣ b - 1 :=
      (Nat.dvd_add_iff_right h0).mpr h1
    have hs := Nat.setGcd_dvd_of_mem (DigitClassification.out_self (b := b) hn)
    have hg := (DigitClassification.sum_congr hb n).gcd_eq
    apply (Nat.dvd_gcd hc hs).trans
    have he : Nat.gcd (b - 1) (DigitClassification.digitSum b n) = Nat.gcd (b - 1) n := by
      simpa [Nat.gcd_comm] using hg.symm
    rw [he]
  · exact Nat.dvd_setGcd_iff.mpr (fun u hu => DigitClassification.out_dvd hb hu)

private theorem DigitClassification.out_closure {b n u : ℕ} (hb : 2 ≤ b)
    (hu : u ∈ AddSubmonoid.closure (DigitClassification.Out b n)) : u = 0 ∨ u ∈ DigitClassification.Out b n := by
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx => exact Or.inr hx
  | zero => exact Or.inl rfl
  | add x y hx hy ihx ihy =>
      rcases ihx with rfl | hx'
      · simpa using ihy
      rcases ihy with rfl | hy'
      · simpa using Or.inr hx'
      exact Or.inr (DigitClassification.out_add hb hx' hy')

private theorem DigitClassification.out_cofinite {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃ T : ℕ, ∀ u ≥ T, 0 < u → Nat.gcd (b - 1) n ∣ u → u ∈ DigitClassification.Out b n := by
  obtain ⟨T, hT⟩ := Nat.exists_mem_closure_of_ge (DigitClassification.Out b n)
  refine ⟨T, fun u hu hu0 hdu => ?_⟩
  have h := DigitClassification.out_closure hb (hT u hu (by rwa [DigitClassification.out_setGcd hb hn]))
  exact h.resolve_left (by omega)

private theorem DigitClassification.reduce_tail {b n j k : ℕ} (hjk : j < k)
    (hk : k ≤ n) (hmod : b ^ j ≡ b ^ k [MOD n]) (e : ℕ) (he : n ≤ e) :
    ∃ i : Fin n, b ^ e ≡ b ^ (n + i.val) [MOD n] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h : e < n + n
    · refine ⟨⟨e - n, by omega⟩, ?_⟩
      rw [Nat.add_sub_of_le he]
    · let earlier := e - (k - j)
      have hs : earlier + (k - j) = e := by dsimp [earlier]; omega
      obtain ⟨i, hi⟩ := ih earlier (by dsimp [earlier]; omega) (by dsimp [earlier]; omega)
      have hstep := DigitClassification.advance hjk.le hmod (e := earlier) (by dsimp [earlier]; omega)
      rw [hs] at hstep
      exact ⟨i, hstep.symm.trans hi⟩

private def DigitClassification.sumPowers (b : ℕ) (l : List ℕ) : ℕ :=
  (l.map (b ^ ·)).sum

private abbrev DigitClassification.inTail (n : ℕ) (e : ℕ) : Prop := n ≤ e ∧ e < n + n

private theorem DigitClassification.to_powers {b n u : ℕ} (hn : 0 < n)
    (hu : u ∈ DigitClassification.Out b n) :
    ∃ l : List ℕ, l.length = u ∧ (∀ e ∈ l, DigitClassification.inTail n e) ∧
      n ∣ DigitClassification.sumPowers b l := by
  obtain ⟨_, N, _, hN, hsum⟩ := hu
  obtain ⟨l, hl, hs⟩ := DigitClassification.expand b (Nat.digits b N)
  rw [Nat.ofDigits_digits] at hs
  obtain ⟨j, k, hjk, hk, hcycle⟩ := DigitClassification.cycle b n hn
  choose i hi using fun e => DigitClassification.reduce_tail hjk hk hcycle (n + e) (by omega)
  let exp := fun e : ℕ => n + (i e).val
  refine ⟨l.map exp, by simpa [hl] using hsum, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (i e).isLt _⟩
  · have hmod := DigitClassification.sum_mod l (fun e => b ^ (n + e)) (fun e => b ^ exp e) hi
    have hm (l : List ℕ) : (l.map (fun e => b ^ (n + e))).sum =
        b ^ n * (l.map (b ^ ·)).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, pow_add b n a, Nat.mul_add]
    rw [hm, hs] at hmod
    simpa [DigitClassification.sumPowers, List.map_map, Function.comp_def] using
      (hmod.dvd_iff (dvd_refl n)).mp (dvd_mul_of_dvd_right hN (b ^ n))

private theorem DigitClassification.from_powers {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (l : List ℕ) (hl : 0 < l.length) (hdiv : n ∣ DigitClassification.sumPowers b l) :
    l.length ∈ DigitClassification.Out b n := by
  obtain ⟨j, k, hjk, hk, hcycle⟩ := DigitClassification.cycle b n hn
  obtain ⟨W, hWdigits, hW⟩ := DigitClassification.realize (by omega) hjk hk hcycle l
  have hdvd : n ∣ W :=
    (hW.dvd_iff (dvd_refl n)).mpr (dvd_mul_of_dvd_right hdiv _)
  have hbound := Nat.sum_le_ofDigits (Nat.digits b W) (by omega : 1 ≤ b)
  rw [Nat.ofDigits_digits, hWdigits] at hbound
  exact ⟨hl, W, lt_of_lt_of_le hl hbound, hdvd, hWdigits⟩

private def DigitClassification.powerResidues (b n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i => b ^ (n + i) % n)

private def DigitClassification.residueSums (b n : ℕ) : ℕ → Finset ℕ :=
  Nat.rec (motive := fun _ => Finset ℕ) {0}
    (fun _ sums => sums.biUnion
      (fun r => (DigitClassification.powerResidues b n).image (fun a => (r + a) % n)))

private theorem DigitClassification.residue_spec (b n : ℕ) (u r : ℕ) :
    r ∈ DigitClassification.residueSums b n u ↔
      ∃ l : List ℕ, l.length = u ∧ (∀ e ∈ l, DigitClassification.inTail n e) ∧
        DigitClassification.sumPowers b l % n = r := by
  induction u generalizing r with
  | zero =>
    simp [DigitClassification.residueSums, DigitClassification.sumPowers, eq_comm]
  | succ u ih =>
    change r ∈ (DigitClassification.residueSums b n u).biUnion _ ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_image, DigitClassification.powerResidues,
      Finset.mem_range, ih]
    constructor
    · rintro ⟨prev, ⟨l, hlen, htail, hsum⟩, residue, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨(n + i) :: l, by simp [hlen], ?_, ?_⟩
      · simpa using ⟨⟨Nat.le_add_right n i, by omega⟩, htail⟩
      · rw [← hsum]
        simp only [DigitClassification.sumPowers, List.map_cons, List.sum_cons]
        rw [Nat.add_mod, add_comm]
    · rintro ⟨l, hlen, htail, hsum⟩
      cases l with
      | nil => simp at hlen
      | cons e l =>
        have he := htail e (by simp)
        have hlt : e - n < n := by omega
        refine ⟨DigitClassification.sumPowers b l % n, ⟨l, by simpa using hlen,
          fun x hx => htail x (List.mem_cons_of_mem _ hx), rfl⟩,
          b ^ (n + (e - n)) % n, ⟨e - n, hlt, rfl⟩, ?_⟩
        rw [Nat.add_sub_of_le he.1, ← hsum]
        simp only [DigitClassification.sumPowers, List.map_cons, List.sum_cons]
        simp [add_comm]

private theorem DigitClassification.shorter (b n a : ℕ) (hn : 0 < n) (ha : 0 < a)
    (l : List ℕ) (hl : n * a ≤ l.length) :
    ∃ m : List ℕ, m.length < l.length ∧ (∀ e ∈ m, e ∈ l) ∧
      m.length ≡ l.length [MOD a] ∧
      DigitClassification.sumPowers b m ≡ DigitClassification.sumPowers b l [MOD n] := by
  let initial (i : Fin (l.length + 1)) := l.take i.val
  let state (i : Fin (l.length + 1)) : Fin n × Fin a :=
    (⟨DigitClassification.sumPowers b (initial i) % n, Nat.mod_lt _ hn⟩,
      ⟨(initial i).length % a, Nat.mod_lt _ ha⟩)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simpa using hl)
  have cut (i j : Fin (l.length + 1)) (hij : i.val < j.val) (heq : state i = state j) :
      ∃ m : List ℕ, m.length < l.length ∧ (∀ e ∈ m, e ∈ l) ∧
        m.length ≡ l.length [MOD a] ∧
        DigitClassification.sumPowers b m ≡ DigitClassification.sumPowers b l [MOD n] := by
    have hs := congrArg (fun p : Fin n × Fin a => p.1.val) heq
    have ht := congrArg (fun p : Fin n × Fin a => p.2.val) heq
    change DigitClassification.sumPowers b (l.take i.val) ≡
      DigitClassification.sumPowers b (l.take j.val) [MOD n] at hs
    change (l.take i.val).length ≡ (l.take j.val).length [MOD a] at ht
    let m := l.take i.val ++ l.drop j.val
    have hil : i.val ≤ l.length := by omega
    have hjl : j.val ≤ l.length := by omega
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · simp only [m, List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hil]
      omega
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · have hm := ht.add (Nat.ModEq.refl (l.drop j.val).length)
      rw [← List.length_append, ← List.length_append, List.take_append_drop] at hm
      exact hm
    · have hm := hs.add (Nat.ModEq.refl (DigitClassification.sumPowers b (l.drop j.val)))
      have happ (p q : List ℕ) : DigitClassification.sumPowers b (p ++ q) =
          DigitClassification.sumPowers b p + DigitClassification.sumPowers b q := by
        simp [DigitClassification.sumPowers]
      rw [← happ, ← happ, List.take_append_drop] at hm
      exact hm
  have hd : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hd with h | h
  · exact cut i j h heq
  · exact cut j i h heq.symm

private theorem DigitClassification.compress (b n a : ℕ) (hn : 0 < n) (ha : 0 < a)
    (l : List ℕ) (h : ∀ e ∈ l, DigitClassification.inTail n e)
    (hdvd : n ∣ DigitClassification.sumPowers b l) :
    ∃ m : List ℕ, m.length < n * a ∧ (∀ e ∈ m, DigitClassification.inTail n e) ∧
      m.length ≡ l.length [MOD a] ∧ n ∣ DigitClassification.sumPowers b m := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | h length ih =>
    by_cases hsmall : l.length < n * a
    · exact ⟨l, hsmall, h, hlen ▸ Nat.ModEq.refl l.length, hdvd⟩
    · obtain ⟨m, hm, hsub, hlenmod, hsum⟩ :=
        DigitClassification.shorter b n a hn ha l (Nat.le_of_not_gt hsmall)
      have hdivm := (hsum.dvd_iff (dvd_refl n)).mpr hdvd
      obtain ⟨result, hr, htail, hmod, hdiv⟩ := ih m.length (by omega) m
        (fun e he => h e (hsub e he)) hdivm rfl
      exact ⟨result, hr, htail, hmod.trans (hlen ▸ hlenmod), hdiv⟩

private theorem DigitClassification.large (b n u : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hdu : Nat.gcd (b - 1) n ∣ u) (hu : 0 < u)
    (hlarge : n * DigitClassification.digitSum b n ≤ u) :
    u ∈ DigitClassification.Out b n := by
  let a := DigitClassification.digitSum b n
  have ha : 0 < a := DigitClassification.sum_pos (by omega)
  obtain ⟨threshold, ht⟩ := DigitClassification.out_cofinite hb hn
  let v := u + a * ((Nat.gcd (b - 1) n) * threshold)
  have hv : threshold ≤ v := by
    have hd : 0 < Nat.gcd (b - 1) n := Nat.gcd_pos_of_pos_right _ (by omega)
    have hmul := Nat.mul_le_mul_right threshold (Nat.succ_le_of_lt (Nat.mul_pos ha hd))
    have hle : threshold ≤ a * ((Nat.gcd (b - 1) n) * threshold) := by
      simpa [Nat.mul_assoc] using hmul
    exact hle.trans (Nat.le_add_left _ _)
  have hvOut := ht v hv (by dsimp [v]; omega)
    (dvd_add hdu (by rw [← Nat.mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  obtain ⟨l, hl, htail, hdiv⟩ := DigitClassification.to_powers (by omega) hvOut
  obtain ⟨m, hm, _, hlen, hdivm⟩ := DigitClassification.compress b n a (by omega) ha l htail hdiv
  have hlen' : m.length ≡ u [MOD a] := by
    rw [hl] at hlen
    have hz : a * ((Nat.gcd (b - 1) n) * threshold) ≡ 0 [MOD a] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hvmod : v ≡ u [MOD a] := by
      simpa only [v, add_zero] using (Nat.ModEq.refl u).add hz
    exact hlen.trans hvmod
  have hle : m.length ≤ u := by change n * a ≤ u at hlarge; omega
  obtain ⟨q, hq⟩ : a ∣ u - m.length := by
    apply (Nat.left_modEq_add_iff (a := m.length)).mp
    rwa [Nat.add_sub_of_le hle]
  have huEq : m.length + a * q = u := by
    rw [← hq, Nat.add_sub_of_le hle]
  obtain ⟨base, hbaseLen, _, hbaseDiv⟩ :=
    DigitClassification.to_powers (by omega : 0 < n) (DigitClassification.out_self (b := b) hn)
  have repeatExists (q : ℕ) :
      ∃ p : List ℕ, p.length = a * q ∧ n ∣ DigitClassification.sumPowers b p := by
    induction q with
    | zero => exact ⟨[], by simp, by simp [DigitClassification.sumPowers]⟩
    | succ q ih =>
      obtain ⟨p, hplen, hpdiv⟩ := ih
      refine ⟨p ++ base, by simp [hplen, hbaseLen, Nat.mul_succ, a], ?_⟩
      simpa [DigitClassification.sumPowers] using dvd_add hpdiv hbaseDiv
  obtain ⟨p, hpLen, hpDiv⟩ := repeatExists q
  have hfinal : (m ++ p).length = u := by simp [hpLen, huEq]
  rw [← hfinal]
  apply DigitClassification.from_powers hb (by omega)
  · rwa [hfinal]
  · simpa [DigitClassification.sumPowers] using dvd_add hdivm hpDiv

theorem wishpool_solution : wishpool_target_prop := by
  intro b n hb hn
  dsimp only
  intro _ _ _ u hu
  change u ∈ DigitClassification.Out b n ↔
    Nat.gcd (b - 1) n ∣ u ∧ (n * DigitClassification.digitSum b n ≤ u ∨
      0 ∈ DigitClassification.residueSums b n u)
  have hspec := DigitClassification.residue_spec b n u 0
  constructor
  · intro hout
    obtain ⟨l, hl, ht, hd⟩ := DigitClassification.to_powers (by omega) hout
    exact ⟨DigitClassification.out_dvd hb hout, Or.inr
      (hspec.mpr ⟨l, hl, ht, Nat.mod_eq_zero_of_dvd hd⟩)⟩
  · rintro ⟨hdu, hlarge | htest⟩
    · exact DigitClassification.large b n u hb hn hdu hu hlarge
    · obtain ⟨l, hl, _, hd⟩ := hspec.mp htest
      rw [← hl]
      exact DigitClassification.from_powers hb (by omega) l (by omega)
        (Nat.dvd_of_mod_eq_zero hd)
