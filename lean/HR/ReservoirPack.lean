import HR.ReservoirColumns

/-!
Place a finite bin of tiles in the current reservoir columns.
Only the strip that uses the last tile can spend the extra end-width allowance.
-/

noncomputable section

namespace HR

private def tileWidth (U : Multiset ℕ) : ℝ := (U.map fun n => (tile n).w).sum

private def stripTile (h : ℝ) (n : ℕ) : Prop :=
  0 < (tile n).h ∧ (tile n).h < (tile n).w ∧ (tile n).w < h

private def columnCharge (C : Multiset Box) : ℝ := shortSum C + longSum C

private theorem charge_add (C K : Multiset Box) :
    columnCharge (C + K) = columnCharge C + columnCharge K := by
  simp [columnCharge, longSum, shortSum]
  ring

private theorem charge_cons (c : Box) (C : Multiset Box) :
    columnCharge (c ::ₘ C) = c.h + c.w + columnCharge C := by
  simp [columnCharge, longSum, shortSum]
  ring

private theorem charge_zero : columnCharge 0 = 0 := by simp [columnCharge, longSum, shortSum]

private theorem long_add (C K : Multiset Box) : longSum (C + K) = longSum C + longSum K := by
  simp [longSum]

private theorem short_add (C K : Multiset Box) : shortSum (C + K) = shortSum C + shortSum K := by
  simp [shortSum]

private theorem tileWidth_nonneg (U : Multiset ℕ) : 0 ≤ tileWidth U := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hz
  exact (tile_good n).1

/-- Select tiles that fit until every unused tile is wider than the remaining space. -/
private theorem fill_width (N : Multiset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ U D, U + D = N ∧ tileWidth U ≤ w ∧
      ∀ n ∈ D, w - tileWidth U < (tile n).w := by
  induction N using Multiset.induction_on generalizing w with
  | empty =>
    exact ⟨0, 0, by simp, by simpa [tileWidth] using hw, by simp⟩
  | cons n N ih =>
    by_cases hfit : (tile n).w ≤ w
    · obtain ⟨U, D, hsum, hU, hmax⟩ := ih (sub_nonneg.mpr hfit)
      refine ⟨n ::ₘ U, D, by rw [Multiset.cons_add, hsum], ?_, ?_⟩
      · simp only [tileWidth, Multiset.map_cons, Multiset.sum_cons] at hU ⊢
        linarith only [hU]
      · intro k hk
        have hp := hmax k hk
        simp only [tileWidth, Multiset.map_cons, Multiset.sum_cons] at hp ⊢
        linarith only [hp]
    · obtain ⟨U, D, hsum, hU, hmax⟩ := ih hw
      refine ⟨U, n ::ₘ D, by rw [Multiset.add_cons, hsum], hU, ?_⟩
      intro k hk
      rcases Multiset.mem_cons.mp hk with rfl | hk
      · exact (sub_le_self _ (tileWidth_nonneg U)).trans_lt (lt_of_not_ge hfit)
      · exact hmax k hk

/-- The part above the strip remains a column when its height is positive. -/
private theorem cut_column (c : Box) {h : ℝ} (hw : 0 ≤ c.w) (hh : 0 ≤ h) (hf : h ≤ c.h) :
    ∃ K, Part {c} ({⟨c.w, h⟩} + K) ∧
      (∀ k ∈ K, k.w = c.w ∧ 0 < k.h) ∧ K.card ≤ 1 ∧ columnCharge K + h ≤ c.h + c.w := by
  let top : Box := ⟨c.w, c.h - h⟩
  have hcut : Part {c} ({⟨c.w, h⟩} + {top}) := Part.splitH c hh hf
  by_cases htop : h < c.h
  · refine ⟨{top}, hcut, ?_, by simp, ?_⟩
    · intro k hk
      obtain rfl : k = top := Multiset.mem_singleton.mp hk
      exact ⟨rfl, sub_pos.mpr htop⟩
    · simp only [columnCharge, shortSum, longSum, Multiset.map_singleton, Multiset.sum_singleton,
        top]
      linarith
  · have hz : top.h = 0 := sub_eq_zero.mpr (le_antisymm (le_of_not_gt htop) hf)
    refine ⟨0, hcut.trans ((Part.ignoreH hz).extraLeft _), by simp, by simp, ?_⟩
    rw [charge_zero, zero_add]
    linarith only [hf, hw]

/-- Fill a strip and return its oriented end if the end has positive width. -/
private theorem finish_shelf (U : Multiset ℕ) {w h : ℝ} (hh : 0 < h)
    (hn : ∀ n ∈ U, stripTile h n) (hfit : tileWidth U ≤ w) :
    ∃ E, Part {⟨w, h⟩} (U.map tile + U.map (above h) + E) ∧
      (∀ e ∈ E, 0 < e.h ∧ e.h ≤ e.w ∧ e.h ≤ h) ∧
      longSum E ≤ max (w - tileWidth U) h ∧ shortSum E ≤ h := by
  let e : Box := ⟨w - tileWidth U, h⟩
  have htiles : ∀ t ∈ U.map tile, t.good ∧ t.h ≤ h := by
    intro t ht
    obtain ⟨n, hnU, rfl⟩ := Multiset.mem_map.mp ht
    have h := hn n hnU
    exact ⟨tile_good n, (h.2.1.trans h.2.2).le⟩
  have hstrip : Part {⟨w, h⟩} (U.map tile + U.map (above h) + {e}) := by
    have hsum : ((U.map tile).map Box.w).sum ≤ w := by
      simpa only [Multiset.map_map, Function.comp_def, tileWidth] using hfit
    have habove : (fun n => (⟨(tile n).w, h - (tile n).h⟩ : Box)) = above h := rfl
    simpa only [Multiset.map_map, Function.comp_def, habove, e, tileWidth] using
      Part.shelf (U.map tile) htiles hsum
  by_cases he : e.w = 0
  · refine ⟨0, hstrip.trans ((Part.ignoreW he).extraLeft _), by simp, ?_, ?_⟩
    · simpa [longSum] using hh.le.trans (le_max_right (w - tileWidth U) h)
    · simpa [shortSum] using hh.le
  · have hpos : 0 < e.w := lt_of_le_of_ne (sub_nonneg.mpr hfit) (Ne.symm he)
    refine ⟨{e.sorted}, hstrip.trans ((Part.sort e).extraLeft _), ?_, ?_, ?_⟩
    · intro a ha
      obtain rfl : a = e.sorted := Multiset.mem_singleton.mp ha
      exact ⟨lt_min hpos hh, (min_le_left _ _).trans (le_max_left _ _), min_le_right _ _⟩
    · simp [longSum, Box.sorted, e]
    · simp [shortSum, Box.sorted, e]

/-- The induction advances either by placing at least one tile or by returning one column. -/
private theorem pack_columns {w h : ℝ} (hh : 0 < h) (hw : h < w)
    (N : Multiset ℕ) (C : Multiset Box) (hc : ∀ c ∈ C, c.w = w ∧ 0 < c.h)
    (hn : ∀ n ∈ N, stripTile h n) :
    ∃ (U D : Multiset ℕ) (F E : Multiset Box),
      U + D = N ∧ (D ≠ 0 → F = 0) ∧
      Part C (U.map tile + U.map (above h) + F + E) ∧
      (∀ c ∈ F, c.w = w ∧ 0 < c.h) ∧ (∀ e ∈ E, 0 < e.h ∧ e.h ≤ e.w ∧ e.h ≤ h) ∧
      longSum E + columnCharge F ≤ columnCharge C + (if N = 0 then 0 else w) ∧
      shortSum E + columnCharge F ≤ columnCharge C := by
  have hwpos := hh.trans hw
  induction hm : N.card + C.card using Nat.strongRecOn generalizing N C with
  | ind m ih =>
    by_cases hN : N = 0
    · subst N
      refine ⟨0, 0, C, 0, by simp, by simp, ?_, hc, by simp, ?_, ?_⟩
      · simpa using Part.refl C
      · simp [longSum]
      · simp [shortSum]
    by_cases hC : C = 0
    · subst C
      refine ⟨0, N, 0, 0, by simp, by simp, ?_, by simp, by simp, ?_, ?_⟩
      · simpa using Part.refl (0 : Multiset Box)
      · simpa [longSum, charge_zero, hN] using hwpos.le
      · simp [shortSum, charge_zero]
    obtain ⟨c, hcC⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hC)
    obtain ⟨tail, rfl⟩ := Multiset.exists_cons_of_mem hcC
    obtain ⟨hcw, hch⟩ := hc c (by simp)
    have htail : ∀ a ∈ tail, a.w = w ∧ 0 < a.h :=
      fun a ha => hc a (Multiset.mem_cons_of_mem ha)
    by_cases hfit : h ≤ c.h
    · obtain ⟨K, hcut, hK, hkcard, hKcost⟩ := cut_column c
        (by rw [hcw]; exact hwpos.le) hh.le hfit
      rw [hcw] at hcut
      obtain ⟨U₁, D₁, htiles, hfitU, hblocked⟩ := fill_width N hwpos.le
      have hUn : ∀ n ∈ U₁, stripTile h n := by
        intro n hnU
        apply hn n
        rw [← htiles]
        exact Multiset.mem_add.mpr (Or.inl hnU)
      have hDn : ∀ n ∈ D₁, stripTile h n := by
        intro n hnD
        apply hn n
        rw [← htiles]
        exact Multiset.mem_add.mpr (Or.inr hnD)
      have hU₁ : U₁ ≠ 0 := by
        intro hU
        have heq : D₁ = N := by simpa [hU] using htiles
        obtain ⟨n, hnN⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hN)
        have hb := hblocked n (by rwa [heq])
        simp [tileWidth, hU] at hb
        exact ((hn n hnN).2.2.trans hw).not_gt hb
      obtain ⟨E₁, hstrip, he₁, hlong₁, hshort₁⟩ := finish_shelf U₁ hh hUn hfitU
      have hspend : longSum E₁ + (if D₁ = 0 then 0 else w) ≤ h + w := by
        by_cases hdone : D₁ = 0
        · rw [ite_eq_left hdone, add_zero]
          have hmax : max (w - tileWidth U₁) h ≤ w :=
            max_le_iff.mpr ⟨sub_le_self _ (tileWidth_nonneg U₁), hw.le⟩
          linarith only [hlong₁.trans hmax, hh]
        · rw [ite_eq_right hdone]
          obtain ⟨n, hnD⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hdone)
          have hrem := (hblocked n hnD).trans (hDn n hnD).2.2
          rw [max_eq_right hrem.le] at hlong₁
          exact add_le_add hlong₁ le_rfl
      have hnextCols : ∀ a ∈ K + tail, a.w = w ∧ 0 < a.h := by
        intro a ha
        rcases Multiset.mem_add.mp ha with ha | ha
        · exact ⟨(hK a ha).1.trans hcw, (hK a ha).2⟩
        · exact htail a ha
      have hsmall : D₁.card + (K + tail).card < m := by
        have hcard := congrArg Multiset.card htiles
        have hused := Multiset.card_pos.mpr hU₁
        simp only [Multiset.card_add, Multiset.card_cons] at hm hcard ⊢
        omega
      obtain ⟨U₂, D, F, E₂, hrest, hfailed, hpart, hF, he₂, hlong₂, hshort₂⟩ :=
        ih _ hsmall D₁ (K + tail) hnextCols hDn rfl
      refine ⟨U₁ + U₂, D, F, E₁ + E₂, by rw [add_assoc, hrest, htiles],
        hfailed, ?_, hF, ?_, ?_, ?_⟩
      · have hone : Part {c} (U₁.map tile + U₁.map (above h) + E₁ + K) :=
          hcut.trans (hstrip.extra K)
        have hhere : Part (c ::ₘ tail) (U₁.map tile + U₁.map (above h) + E₁ + (K + tail)) := by
          rw [← Multiset.singleton_add]
          exact (hone.extra tail).trans (Part.congr (by ac_rfl))
        apply (hhere.trans (hpart.extraLeft _)).trans
        apply Part.congr
        simp only [Multiset.map_add]
        ac_rfl
      · intro e he
        rcases Multiset.mem_add.mp he with he | he
        · exact he₁ e he
        · exact he₂ e he
      · rw [long_add, charge_cons, ite_eq_right hN]
        rw [charge_add] at hlong₂
        linarith only [hlong₂, hspend, hKcost, hcw]
      · rw [short_add, charge_cons]
        rw [charge_add] at hshort₂
        linarith only [hshort₂, hshort₁, hKcost]
    · have hsmall : N.card + tail.card < m := by
        rw [Multiset.card_cons] at hm
        omega
      obtain ⟨U, D, F, E, htiles, hfailed, hpart, hF, he, hl, hs⟩ :=
        ih _ hsmall N tail htail hn rfl
      refine ⟨U, D, F, {c} + E, htiles, hfailed, ?_, hF, ?_, ?_, ?_⟩
      · rw [← Multiset.singleton_add]
        exact (hpart.extraLeft {c}).trans (Part.congr (by ac_rfl))
      · intro e he'
        rcases Multiset.mem_add.mp he' with hce | he'
        · obtain rfl : e = c := Multiset.mem_singleton.mp hce
          have hch' := lt_of_not_ge hfit
          exact ⟨hch, by rw [hcw]; exact (hch'.trans hw).le, hch'.le⟩
        · exact he e he'
      · rw [long_add, show longSum {c} = c.w by simp [longSum], charge_cons]
        linarith only [hl, hch]
      · rw [short_add, show shortSum {c} = c.h by simp [shortSum], charge_cons]
        linarith only [hs, hcw, hwpos]

theorem columns_pack {P : Box} {j : ℕ} {C : Multiset Box}
    (hp : ReservoirInput P) (hj : J₀ ≤ j) (hc : Columns P j C)
    (N : Multiset ℕ) (hn : ∀ n ∈ N, 0 < (tile n).h ∧ (tile n).h < (tile n).w ∧ (tile n).w < b j) :
    ∃ (U D : Multiset ℕ) (C' E : Multiset Box), U + D = N ∧ (D ≠ 0 → C' = 0) ∧
      Part C (U.map tile + U.map (above (b j)) + C' + E) ∧ Columns P j C' ∧
      (∀ e ∈ E, 0 < e.h ∧ e.h ≤ e.w ∧ e.h ≤ b j) ∧
      longSum E + shortSum C' + longSum C' ≤ shortSum C + longSum C + vAt P.w j ∧
      shortSum E + shortSum C' + longSum C' ≤ shortSum C + longSum C := by
  have hh := b_pos (J₀_pos.trans_le hj)
  have hw := b_lt_vAt hp.min_x hj
  obtain ⟨U, D, C', E, htiles, hfailed, hpart, hC', he, hl, hs⟩ :=
    pack_columns hh hw N C hc hn
  refine ⟨U, D, C', E, htiles, hfailed, hpart, hC', he, ?_, ?_⟩
  · unfold columnCharge at hl
    split_ifs at hl <;> linarith only [hl, hh, hw]
  · unfold columnCharge at hs
    linarith only [hs]

end HR
