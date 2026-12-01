import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123592__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a rest
      omega

theorem live_separates (D : α → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b) (hun : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, hun a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      have hc' : (insert z rest).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hzrest]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hc'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a rest
      omega

theorem live_slack1 {ι : Type} (P : ι → Prop) (Dp Dm : ι → α → Prop) (hd : ∀ i, P i → Dp i goal)
    (hopsP : ∀ i a b, ∀ z ∈ bop a b, Dp i z → Dp i a ∨ Dp i b)
    (hopsM : ∀ i a b, ∀ z ∈ bop a b, Dm i z → Dm i a ∨ Dm i b)
    (hun : ∀ i, P i → ∀ a, ∀ z ∈ uop a, Dp i z → Dm i a) :
    ∀ {k : ℕ} {s : Finset α}, live bop uop goal k s → s.card = k →
      ∃ s1 ⊆ s, ∀ i, P i → (∃ w ∈ s, w ∉ s1 ∧ Dp i w) ∨ (∃ w ∈ s1, Dm i w) := by
  intro k
  induction k with
  | zero =>
    intro s h hc
    change s = {goal} at h
    subst h
    simp at hc
  | succ k ih =>
    intro s h hc
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨∅, Finset.empty_subset _, fun i hi => Or.inl ?_⟩
      obtain ⟨w, hw, hD⟩ := live_tight (Dp i) (hd i hi) (hopsP i) skip hc
      exact ⟨w, hw, Finset.notMem_empty w, hD⟩
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      by_cases hab' : a ∉ rest ∧ b ∉ rest
      · obtain ⟨har, hbr⟩ := hab'
        have hbr' : b ∉ rest := hbr
        have hain : a ∉ insert b rest := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hab, har⟩
        rw [Finset.card_insert_of_notMem hain, Finset.card_insert_of_notMem hbr'] at hc
        have hc' : (insert z rest).card = k := by
          rw [Finset.card_insert_of_notMem hzrest]; omega
        obtain ⟨t1, ht1, hP⟩ := ih tail hc'
        by_cases hzt : z ∈ t1
        · refine ⟨insert a (insert b (t1.erase z)), ?_, ?_⟩
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_erase] at hu
            rcases hu with rfl | rfl | ⟨hne, hu⟩
            · simp
            · simp
            · have := ht1 hu
              simp only [Finset.mem_insert] at this
              rcases this with rfl | hr
              · exact absurd rfl hne
              · simp [hr]
          · intro i hi
            rcases hP i hi with ⟨w, hw, hwt, hD⟩ | ⟨w, hw, hD⟩
            · left
              have hwz : w ≠ z := fun e => hwt (e ▸ hzt)
              have hwr : w ∈ rest := by
                simp only [Finset.mem_insert] at hw
                rcases hw with e | hr
                · exact absurd e hwz
                · exact hr
              refine ⟨w, by simp [hwr], ?_, hD⟩
              simp only [Finset.mem_insert, Finset.mem_erase, not_or]
              refine ⟨fun e => har (e ▸ hwr), fun e => hbr (e ▸ hwr), fun h => hwt h.2⟩
            · right
              by_cases hwz : w = z
              · subst hwz
                rcases hopsM i a b w hz hD with h | h
                · exact ⟨a, by simp, h⟩
                · exact ⟨b, by simp, h⟩
              · exact ⟨w, by simp [hwz, hw], hD⟩
        · refine ⟨t1, ?_, ?_⟩
          · intro u hu
            have := ht1 hu
            simp only [Finset.mem_insert] at this
            rcases this with rfl | hr
            · exact absurd hu hzt
            · simp [hr]
          · intro i hi
            rcases hP i hi with ⟨w, hw, hwt, hD⟩ | ⟨w, hw, hD⟩
            · left
              by_cases hwz : w = z
              · subst hwz
                have hat : a ∉ t1 := fun hm => by
                  have := ht1 hm
                  simp only [Finset.mem_insert] at this
                  rcases this with e | hr
                  · exact hout (by rw [← e]; simp)
                  · exact har hr
                have hbt : b ∉ t1 := fun hm => by
                  have := ht1 hm
                  simp only [Finset.mem_insert] at this
                  rcases this with e | hr
                  · exact hout (by rw [← e]; simp)
                  · exact hbr hr
                rcases hopsP i a b w hz hD with h | h
                · exact ⟨a, by simp, hat, h⟩
                · exact ⟨b, by simp, hbt, h⟩
              · have hwr : w ∈ rest := by
                  simp only [Finset.mem_insert] at hw
                  rcases hw with e | hr
                  · exact absurd e hwz
                  · exact hr
                exact ⟨w, by simp [hwr], hwt, hD⟩
            · right
              exact ⟨w, hw, hD⟩
      · have hle : (insert a (insert b rest)).card ≤ rest.card + 1 := by
          rcases not_and_or.mp hab' with h | h
          · have h' : a ∈ rest := not_not.mp h
            rw [Finset.card_insert_of_mem (by simp [h'])]
            exact Finset.card_insert_le b rest
          · have h' : b ∈ rest := not_not.mp h
            rw [Finset.insert_eq_of_mem (show b ∈ rest from h')]
            exact Finset.card_insert_le a rest
        have hc' : (insert z rest).card = k + 1 := by
          rw [Finset.card_insert_of_notMem hzrest]; omega
        refine ⟨∅, Finset.empty_subset _, fun i hi => Or.inl ?_⟩
        obtain ⟨w, hw, hD⟩ := live_tight (Dp i) (hd i hi) (hopsP i) tail hc'
        rcases Finset.mem_insert.mp hw with rfl | hr
        · rcases hopsP i a b w hz hD with h | h
          · exact ⟨a, by simp, Finset.notMem_empty a, h⟩
          · exact ⟨b, by simp, Finset.notMem_empty b, h⟩
        · exact ⟨w, by simp [hr], Finset.notMem_empty w, hD⟩
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      by_cases har : a ∈ rest
      · rw [Finset.insert_eq_of_mem har] at hc
        omega
      · rw [Finset.card_insert_of_notMem har] at hc
        have hc' : (insert z rest).card = k + 1 := by
          rw [Finset.card_insert_of_notMem hzrest]; omega
        refine ⟨{a}, by simp, fun i hi => ?_⟩
        obtain ⟨w, hw, hD⟩ := live_tight (Dp i) (hd i hi) (hopsP i) tail hc'
        rcases Finset.mem_insert.mp hw with rfl | hr
        · exact Or.inr ⟨a, by simp, hun i hi a w hz hD⟩
        · refine Or.inl ⟨w, by simp [hr], ?_, hD⟩
          simp only [Finset.mem_singleton]
          exact fun e => har (e ▸ hr)

theorem build_mono {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∀ j, k ≤ j → build bop uop goal j av := by
  intro j hj
  induction hj with
  | refl => exact h
  | step _ ih => exact Or.inl ih

end Live

section Lists

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : ℕ) (r : List ℕ) : List (List ℕ) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List ℕ} {a b : ℕ} {needed : Finset ℕ}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem recover_kept1 {ws r : List ℕ} {a : ℕ} {needed : Finset ℕ}
    (hp : ws.Perm (a :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a needed) :
    ∃ kept ∈ [r, a :: r], kept.Nodup ∧ kept.toFinset = needed := by
  have har := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a r.toFinset := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a := by
    intro v
    have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a needed := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons] at har
    grind
  by_cases ha : a ∈ needed
  · refine ⟨a :: r, by simp, har, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp, (List.nodup_cons.mp har).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List ℕ} {goal : ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

end Lists

section Search

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero =>
      simp only [enc, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1
      simp only [enc]
      cases b <;> simp <;> omega

def maskN (N : ℕ) : ℕ := 2 ^ N - 1

theorem maskN_testBit (N r : ℕ) : (maskN N).testBit r = decide (r < N) :=
  Nat.testBit_two_pow_sub_one N r

variable (goal mask : ℕ) (prs : List (ℕ × ℕ)) (N J : ℕ)

def prsOf : List (ℕ × ℕ) := (List.range J).map (fun j => (N + j, N + J + j))

def sepF (ws : List ℕ) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) ^^^ (w >>> (N + J)))) 0 &&& maskN J) == maskN J

def monF (ws : List ℕ) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) &&& (maskN J ^^^ (w >>> (N + J))))) 0 &&& maskN J)
    == maskN J

theorem foldr_or_testBit (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) :
    (ws.foldr (fun w acc => acc ||| f w) 0).testBit i = ws.any (fun w => (f w).testBit i) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons, Nat.testBit_or, ih, List.any_cons]
    exact Bool.or_comm _ _

def bop (a b : ℕ) : Finset ℕ := {a &&& b, a ||| b}
def uop (a : ℕ) : Finset ℕ := {mask ^^^ a}

def sepOK (ws : List ℕ) : Bool :=
  prs.all (fun pq => ws.any (fun w => w.testBit pq.1 != w.testBit pq.2))

def monOK (ws : List ℕ) : Bool :=
  prs.all (fun pq => ws.any (fun w => w.testBit pq.1 && !w.testBit pq.2))

theorem sepF_of {ws : List ℕ} (h : sepOK (prsOf N J) ws = true) : sepF N J ws = true := by
  simp only [sepOK, prsOf, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.any_eq_true, bne_iff_ne] at h
  simp only [sepF, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, maskN_testBit, foldr_or_testBit]
  by_cases hi : i < J
  · obtain ⟨w, hw, hd⟩ := h i hi
    simp only [hi, decide_true, Bool.and_true, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    revert hd
    cases w.testBit (N + i) <;> cases w.testBit (N + J + i) <;> simp
  · simp [hi]

theorem monF_of {ws : List ℕ} (h : monOK (prsOf N J) ws = true) : monF N J ws = true := by
  simp only [monOK, prsOf, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [monF, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, maskN_testBit, foldr_or_testBit]
  by_cases hi : i < J
  · obtain ⟨w, hw, hd1, hd2⟩ := h i hi
    simp only [hi, decide_true, Bool.and_true, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      maskN_testBit, hd1, hd2]
    simp [hi]
  · simp [hi]

def partGo : List ℕ → ℕ → Bool
  | [], acc => (acc &&& maskN J) == maskN J
  | w :: rest, acc => partGo rest (acc ||| ((w >>> N) &&& (maskN J ^^^ (w >>> (N + J))))) ||
      partGo rest (acc ||| ((maskN J ^^^ (w >>> N)) &&& (w >>> (N + J))))

def partF (ws : List ℕ) : Bool := partGo N J ws 0

theorem partGo_of (S : ℕ → Prop) [DecidablePred S] : ∀ (ws : List ℕ) (acc : ℕ),
    (∀ i < J, acc.testBit i = true ∨ ∃ w ∈ ws,
      (if S w then ((maskN J ^^^ (w >>> N)) &&& (w >>> (N + J)))
        else ((w >>> N) &&& (maskN J ^^^ (w >>> (N + J))))).testBit i = true) →
    partGo N J ws acc = true := by
  intro ws
  induction ws with
  | nil =>
    intro acc h
    simp only [partGo, beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, maskN_testBit]
    by_cases hi : i < J
    · rcases h i hi with h | ⟨w, hw, _⟩
      · simp [h, hi]
      · simp at hw
    · simp [hi]
  | cons w rest ih =>
    intro acc h
    simp only [partGo, Bool.or_eq_true]
    by_cases hS : S w
    · right
      apply ih
      intro i hi
      rcases h i hi with h | ⟨u, hu, hb⟩
      · left; simp [Nat.testBit_or, h]
      · rcases List.mem_cons.mp hu with e | hu
        · subst e
          left; rw [ite_eq_left hS] at hb; simp [Nat.testBit_or, hb]
        · right; exact ⟨u, hu, hb⟩
    · left
      apply ih
      intro i hi
      rcases h i hi with h | ⟨u, hu, hb⟩
      · left; simp [Nat.testBit_or, h]
      · rcases List.mem_cons.mp hu with e | hu
        · subst e
          left; rw [ite_eq_right hS] at hb; simp [Nat.testBit_or, hb]
        · right; exact ⟨u, hu, hb⟩

theorem partF_of_monF {ws : List ℕ} (h : monF N J ws = true) : partF N J ws = true := by
  apply partGo_of N J (fun _ => False) ws 0
  intro i hi
  right
  simp only [monF, beq_iff_eq] at h
  have hb : (ws.foldr (fun w acc => acc ||| ((w >>> N) &&& (maskN J ^^^ (w >>> (N + J))))) 0).testBit i
      = true := by
    have := congrArg (fun x => Nat.testBit x i) h
    simp only [Nat.testBit_and, maskN_testBit, hi, decide_true, Bool.and_true] at this
    exact this
  rw [foldr_or_testBit, List.any_eq_true] at hb
  obtain ⟨w, hw, hb⟩ := hb
  exact ⟨w, hw, by simpa using hb⟩

variable (nt : Bool)

def uopN (a : ℕ) : Finset ℕ := if nt then {mask ^^^ a} else ∅

theorem bop_comm (a b : ℕ) : bop a b = bop b a := by
  simp [bop, Nat.land_comm, Nat.lor_comm, Finset.pair_comm]

def Dpq (pq : ℕ × ℕ) (w : ℕ) : Prop := w.testBit pq.1 ≠ w.testBit pq.2

theorem bop_D (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b) (hdz : Dpq pq z) : Dpq pq a ∨ Dpq pq b := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  unfold Dpq at hdz ⊢
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem bop_O (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b)
    (hdz : z.testBit pq.1 = true ∧ z.testBit pq.2 = false) :
    (a.testBit pq.1 = true ∧ a.testBit pq.2 = false) ∨
      (b.testBit pq.1 = true ∧ b.testBit pq.2 = false) := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem sep_of_live (hD : ∀ pq ∈ prs, Dpq pq goal)
    (hM : ∀ pq ∈ prs, mask.testBit pq.1 = mask.testBit pq.2)
    {k : ℕ} {ws : List ℕ} (h : live bop (uopN mask nt) goal k ws.toFinset) :
    sepOK prs ws = true := by
  simp only [sepOK, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro pq hpq
  obtain ⟨w, hw, hd⟩ := live_separates (Dpq pq) (hD pq hpq) (bop_D pq)
    (by
      intro a z hz hdz
      unfold uopN at hz
      split at hz
      · simp only [Finset.mem_singleton] at hz
        subst hz
        unfold Dpq at hdz ⊢
        have hm := hM pq hpq
        revert hdz
        simp only [Nat.testBit_xor, hm]
        cases mask.testBit pq.2 <;> cases a.testBit pq.1 <;> cases a.testBit pq.2 <;> simp
      · simp at hz) h
  exact ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem mon_of_live (hO : ∀ pq ∈ prs, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false)
    {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bop (uopN mask nt) goal k ws.toFinset)
    (hc : nt = false ∨ ws.length = k + 1) : monOK prs ws = true := by
  simp only [monOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  intro pq hpq
  rcases hc with hnt | hc
  · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
      (hO pq hpq) (bop_O pq) (by intro a z hz; simp [uopN, hnt] at hz) h
    exact ⟨w, List.mem_toFinset.mp hw, hd⟩
  · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
      (hO pq hpq) (bop_O pq) h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem bop_M (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b)
    (hdz : z.testBit pq.1 = false ∧ z.testBit pq.2 = true) :
    (a.testBit pq.1 = false ∧ a.testBit pq.2 = true) ∨
      (b.testBit pq.1 = false ∧ b.testBit pq.2 = true) := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem part_of_live (hO : ∀ pq ∈ prsOf N J, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false)
    (hM1 : ∀ pq ∈ prsOf N J, mask.testBit pq.1 = true ∧ mask.testBit pq.2 = true)
    {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bop (uopN mask nt) goal k ws.toFinset)
    (hc : ws.length = k) : partF N J ws = true := by
  have hcard : ws.toFinset.card = k := by rw [List.toFinset_card_of_nodup hn, hc]
  obtain ⟨s1, hs1, hP⟩ := live_slack1 (fun pq => pq ∈ prsOf N J)
    (fun pq w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
    (fun pq w => w.testBit pq.1 = false ∧ w.testBit pq.2 = true)
    (fun pq hpq => hO pq hpq) (fun pq a b z hz hd => bop_O pq a b z hz hd)
    (fun pq a b z hz hd => bop_M pq a b z hz hd)
    (by
      intro pq hpq a z hz hd
      unfold uopN at hz
      split at hz
      · simp only [Finset.mem_singleton] at hz
        subst hz
        have hm := hM1 pq hpq
        simp only [Nat.testBit_xor, hm.1, hm.2] at hd
        revert hd
        cases a.testBit pq.1 <;> cases a.testBit pq.2 <;> simp
      · simp at hz) h hcard
  apply partGo_of N J (fun w => w ∈ s1) ws 0
  intro i hi
  right
  have hpq : (N + i, N + J + i) ∈ prsOf N J := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  rcases hP _ hpq with ⟨w, hw, hws1, hD⟩ | ⟨w, hw, hD⟩
  · refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    simp only at hD
    simp [hws1, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, maskN_testBit, hi, hD.1, hD.2]
  · refine ⟨w, List.mem_toFinset.mp (hs1 hw), ?_⟩
    simp only at hD
    simp [hw, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, maskN_testBit, hi, hD.1, hD.2]

end Search

section Circ

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) :
    W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] =
      if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h, List.getElem?_eq_getElem h]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]
    rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · have h2 : (W.getD r []).length ≤ i := by rw [hl _ (row_of_lt h)]; exact hi
    exact List.getD_eq_default _ _ h2
  · rw [row_of_ge (Nat.le_of_not_lt h)]
    rfl

def okGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L N : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = N) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < N → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (N ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have hm := row_of_lt h
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ hm] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]
    rw [(hz r).2 (by omega)]
    rfl

theorem gate_step {W : List (List Bool)} {L N : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = N) (av : Finset ℕ) (hmask : maskN N ∈ av) (hinv : ∀ i, beh W i ∈ av)
    (g : Gate) (hg : okGate g) :
    ∃ z, (z ∈ av ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bop a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uop (maskN N) a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hbeyond := beh_beyond hl (le_refl L)
  have hi : ∀ i r, N ≤ r → (beh W i).testBit r = false := by
    intro i r hr
    rw [beh_testBit, row_of_ge (by omega)]
    rfl
  have hmk : ∀ r, N ≤ r → (maskN N).testBit r = false := by
    intro r hr
    rw [maskN_testBit]
    simp; omega
  have hmk' : ∀ r, r < N → (maskN N).testBit r = true := by
    intro r hr
    rw [maskN_testBit]
    simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨maskN N, Or.inl hmask, beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], fun hr => hmk r hr⟩
    · refine ⟨0, Or.inl (hbeyond ▸ hinv L), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨maskN N, Or.inl hmask, beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], fun hr => hmk r hr⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => hi i r hr⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => hi i r hr⟩
    · refine ⟨maskN N ^^^ beh W i, Or.inr (Or.inr ⟨rfl, beh W i, hinv i, by simp [uop]⟩),
        beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases e : beh W i = beh W j
        · left; rw [e, Nat.and_self]; exact hinv j
        · right; left; exact ⟨_, hinv i, _, hinv j, e, by simp [bop]⟩
      · intro r
        exact ⟨fun _ => by simp [Nat.testBit_and, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_and, hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases e : beh W i = beh W j
        · left; rw [e, Nat.or_self]; exact hinv j
        · right; left; exact ⟨_, hinv i, _, hinv j, e, by simp [bop]⟩
      · intro r
        exact ⟨fun _ => by simp [Nat.testBit_or, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_or, hi i r hr, hi j r hr]⟩
    · refine ⟨maskN N ^^^ beh W i, Or.inr (Or.inr ⟨rfl, beh W i, hinv i, by simp [uop]⟩),
        beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih =>
    intro W
    show stepAll gs (W.map (fun w => step w g)) = _
    rw [ih, List.map_map]
    rfl

def rowsOf (n m : ℕ) (ex : List (Fin n × Fin m)) : List (List Bool) :=
  ((List.finRange n).flatMap fun u => (List.finRange m).map fun v => oneEach u v) ++
    ex.map (fun p => oneEach p.1 p.2)

def goalOf {n m : ℕ} (A : Fin n → Fin m → Bool) (ex : List (Fin n × Fin m)) : List Bool :=
  ((List.finRange n).flatMap fun u => (List.finRange m).map fun v => A u v) ++
    ex.map (fun p => A p.1 p.2)

theorem rows_len (n m : ℕ) (ex : List (Fin n × Fin m)) :
    ∀ w ∈ rowsOf n m ex, w.length = n + m := by
  intro w hw
  simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and] at hw
  rcases hw with ⟨u, v, rfl⟩ | ⟨p, _, rfl⟩ <;> simp [oneEach]

theorem beh_bound (W : List (List Bool)) (i : ℕ) : beh W i < 2 ^ W.length := by
  apply Nat.lt_pow_two_of_testBit
  intro r hr
  rw [beh_testBit, row_of_ge hr]
  rfl

def clean (mask w : ℕ) : Bool := w != 0 && w != mask

def binary (mask a b : ℕ) : Finset ℕ := (bop a b).filter (clean mask · = true)
def unary (mask a : ℕ) : Finset ℕ := (uop mask a).filter (clean mask · = true)

theorem and_mask (N x : ℕ) (hx : x < 2 ^ N) : x &&& maskN N = x := by
  rw [maskN, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem or_mask (N x : ℕ) (hx : x < 2 ^ N) : x ||| maskN N = maskN N := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_or, maskN_testBit]
  by_cases h : r < N
  · simp [h]
  · rw [Nat.testBit_eq_false_of_lt (by
          exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)) : x < 2 ^ r)]
    simp [h]

theorem clean_gate (N a b z : ℕ) (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (hz : clean (maskN N) z = true) (h : z ∈ bop a b) :
    z = a ∨ z = b ∨ (clean (maskN N) a = true ∧ clean (maskN N) b = true) := by
  simp only [clean, Bool.and_eq_true, bne_iff_ne] at hz ⊢
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at h
  by_cases a0 : a = 0
  · subst a
    rcases h with h | h
    · simp at h
      exact absurd h hz.1
    · right; left; simpa using h
  by_cases b0 : b = 0
  · subst b
    rcases h with h | h
    · simp at h
      exact absurd h hz.1
    · left; simpa using h
  by_cases am : a = maskN N
  · subst a
    rcases h with h | h
    · right; left; rwa [Nat.land_comm, and_mask N b hb] at h
    · rw [Nat.lor_comm, or_mask N b hb] at h
      exact absurd h hz.2
  by_cases bm : b = maskN N
  · subst b
    rcases h with h | h
    · left; rwa [and_mask N a ha] at h
    · rw [or_mask N a ha] at h
      exact absurd h hz.2
  exact Or.inr (Or.inr ⟨⟨a0, am⟩, b0, bm⟩)

theorem to_build_clean (N goal : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, okGate g)
    (hgoal : clean (maskN N) goal = true) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = N →
      (∀ a ∈ av, a < 2 ^ N) →
      (∀ i, clean (maskN N) (beh W i) = true → beh W i ∈ av) → ∀ o, beh (stepAll gs W) o = goal →
      build (binary (maskN N)) (unary (maskN N)) goal gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ _ hinv o ho
    exact ho ▸ hinv o (ho ▸ hgoal)
  | cons g gs ih =>
    intro L W av hl hN hbounded hinv o ho
    let pool := insert 0 (insert (maskN N) av)
    have read : ∀ i, beh W i ∈ pool := by
      intro i
      by_cases h : clean (maskN N) (beh W i) = true
      · simp [pool, hinv i h]
      · simp only [clean, Bool.and_eq_true, bne_iff_ne, not_and_or, not_not] at h
        rcases h with h | h <;> simp [pool, h]
    obtain ⟨z, hz, hbz⟩ := gate_step hl hN pool (by simp [pool]) read g (hg g (by simp))
    have nextLen : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      simp [step, hl w0 hw0]
    have nextN : (W.map (fun w => step w g)).length = N := by simp [hN]
    have zBound : z < 2 ^ N := by
      rw [← hbz, ← nextN]
      exact beh_bound _ L
    have zPool : ∀ w ∈ insert z av, w < 2 ^ N := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact zBound
      · exact hbounded w hw
    have go (av' : Finset ℕ) (hs : av ⊆ av') (hb : ∀ a ∈ av', a < 2 ^ N)
        (hnew : clean (maskN N) z = true → z ∈ av') :
        build (binary (maskN N)) (unary (maskN N)) goal gs.length av' := by
      apply ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av' nextLen nextN hb _ o ho
      intro i hc
      by_cases hi : i = L
      · subst i; rw [hbz] at hc ⊢; exact hnew hc
      · rw [beh_old hl g hi] at hc ⊢; exact hs (hinv i hc)
    change build _ _ _ (gs.length + 1) av
    by_cases hc : clean (maskN N) z = true
    · have get (w : ℕ) (hw : w ∈ pool) (h : clean (maskN N) w = true) : w ∈ av := by
        simp only [clean, Bool.and_eq_true, bne_iff_ne] at h
        simpa [pool, h.1, h.2] using hw
      rcases hz with hz | ⟨a, ha, b, hb, hab, hz⟩ | ⟨_, a, ha, hz⟩
      · exact Or.inl (go av (fun _ h => h) hbounded (fun _ => get z hz hc))
      · have bounded (w : ℕ) (hw : w ∈ pool) : w < 2 ^ N := by
          simp only [pool, Finset.mem_insert] at hw
          rcases hw with rfl | rfl | hw
          · positivity
          · unfold maskN
            exact Nat.sub_lt (by positivity) (by decide)
          · exact hbounded w hw
        rcases clean_gate N a b z (bounded _ ha) (bounded _ hb) hc hz with he | he | h
        · exact Or.inl (go av (fun _ h => h) hbounded (fun _ => by rw [he]; exact get a ha (by rwa [← he])))
        · exact Or.inl (go av (fun _ h => h) hbounded (fun _ => by rw [he]; exact get b hb (by rwa [← he])))
        · exact Or.inr (Or.inl ⟨a, get _ ha h.1, b, get _ hb h.2, hab, z,
            Finset.mem_filter.mpr ⟨hz, hc⟩, go (insert z av) (Finset.subset_insert _ _) zPool
              (fun _ => Finset.mem_insert_self _ _)⟩)
      · by_cases ha' : clean (maskN N) a = true
        · exact Or.inr (Or.inr ⟨a, get _ ha ha', z, Finset.mem_filter.mpr ⟨hz, hc⟩,
            go (insert z av) (Finset.subset_insert _ _) zPool (fun _ => Finset.mem_insert_self _ _)⟩)
        · simp only [clean, Bool.and_eq_true, bne_iff_ne, not_and_or, not_not] at ha'
          simp only [uop, Finset.mem_singleton] at hz
          rcases ha' with rfl | rfl <;> simp [hz, clean] at hc
    · exact Or.inl (go av (fun _ h => h) hbounded (fun h => absurd h hc))

end Circ

namespace Search

structure Problem where
  goal : ℕ
  mask : ℕ
  offset : ℕ
  width : ℕ
  pairMask : ℕ

def force (x : ℕ) (f : ℕ → Bool) : Bool :=
  match Nat.succ x with
  | 0 => f 0
  | Nat.succ y => f y

theorem force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := rfl

def differs (p : Problem) (w : ℕ) : ℕ :=
  ((w >>> p.offset) ^^^ (w >>> (p.offset + p.width))) &&& p.pairMask

def forward (p : Problem) (w : ℕ) : ℕ :=
  (w >>> p.offset) &&& (p.pairMask ^^^ (w >>> (p.offset + p.width))) &&& p.pairMask

def combine (f : ℕ → ℕ) (ws : List ℕ) : ℕ :=
  ws.foldr (fun w acc => acc ||| f w) 0

theorem combine_mask (f : ℕ → ℕ) (ws : List ℕ) (m : ℕ) :
    combine (fun w => f w &&& m) ws = combine f ws &&& m := by
  induction ws with
  | nil => simp [combine]
  | cons w ws ih =>
    simp only [combine, List.foldr_cons] at ih ⊢
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    generalize (m.testBit i) = z
    cases z <;> simp

theorem differs_ok {p : Problem} (hs : p.pairMask = maskN p.width) {ws : List ℕ}
    (h : sepOK (prsOf p.offset p.width) ws = true) :
    combine (differs p) ws = p.pairMask := by
  have t := sepF_of p.offset p.width h
  unfold sepF at t
  simp only [beq_iff_eq] at t
  unfold differs
  rw [combine_mask]
  simpa only [combine, hs] using t

theorem forward_ok {p : Problem} (hs : p.pairMask = maskN p.width) {ws : List ℕ}
    (h : monOK (prsOf p.offset p.width) ws = true) :
    combine (forward p) ws = p.pairMask := by
  have t := monF_of p.offset p.width h
  unfold monF at t
  simp only [beq_iff_eq] at t
  unfold forward
  rw [combine_mask]
  simpa only [combine, hs] using t

def polarityWords (p : Problem) (ws : List ℕ) : List (ℕ × ℕ) :=
  ws.map fun w => ((w >>> p.offset) &&& (p.pairMask ^^^ (w >>> (p.offset + p.width))),
    (p.pairMask ^^^ (w >>> p.offset)) &&& (w >>> (p.offset + p.width)))

def slowSigns (mask : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => (acc &&& mask) == mask
  | (a, b) :: rest, acc => slowSigns mask rest (acc ||| a) || slowSigns mask rest (acc ||| b)

theorem slowSigns_eq (p : Problem) (h : p.pairMask = maskN p.width) (ws : List ℕ) (acc : ℕ) :
    slowSigns p.pairMask (polarityWords p ws) acc = partGo p.offset p.width ws acc := by
  induction ws generalizing acc with
  | nil => simp [slowSigns, polarityWords, partGo, h]
  | cons w ws ih =>
    simp only [slowSigns, polarityWords, List.map_cons, partGo, ← h]
    rw [← polarityWords, ih, ih]

def anySign (ws : List (ℕ × ℕ)) : ℕ :=
  ws.foldr (fun (a, b) rest => (rest ||| a) ||| b) 0

theorem slowSigns_possible (mask : ℕ) (ws : List (ℕ × ℕ)) (acc : ℕ)
    (h : slowSigns mask ws acc = true) :
    ((acc ||| anySign ws) &&& mask) == mask := by
  induction ws generalizing acc with
  | nil => simpa [slowSigns, anySign] using h
  | cons w rest ih =>
    obtain ⟨a, b⟩ := w
    simp only [slowSigns, Bool.or_eq_true] at h
    simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hm : mask.testBit i = true
    · have choice : ((acc.testBit i || (anySign rest).testBit i) || a.testBit i) ||
          b.testBit i = true := by
        rcases h with h | h
        · have e := congrArg (fun x : ℕ => x.testBit i) (beq_iff_eq.mp (ih _ h))
          simp only [Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true] at e
          rw [Bool.or_eq_true] at e ⊢
          aesop
        · have e := congrArg (fun x : ℕ => x.testBit i) (beq_iff_eq.mp (ih _ h))
          simp only [Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true] at e
          rw [Bool.or_eq_true] at e ⊢
          aesop
      simpa only [anySign, List.foldr_cons, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true,
        Bool.or_assoc, Bool.decide_eq_true] using choice
    · have hfalse : mask.testBit i = false := Bool.eq_false_of_not_eq_true hm
      simp [Nat.testBit_and, hfalse]

def cacheSigns : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ × ℕ)
  | [] => (0, [])
  | (a, b) :: ws =>
    match cacheSigns ws with
    | (rest, entries) => ((rest ||| a) ||| b, (a, b, rest) :: entries)

theorem cacheSigns_mask (ws : List (ℕ × ℕ)) : (cacheSigns ws).1 = anySign ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a, b⟩ := w
    simpa [cacheSigns, anySign] using congrArg (fun n => n ||| a ||| b) ih

def fastSigns (mask : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], acc => (acc &&& mask) == mask
  | (a, b, rest) :: ws, acc =>
    (acc &&& mask) == mask ||
      (force (acc ||| a) fun u =>
        ((u ||| rest) &&& mask) == mask && fastSigns mask ws u) ||
      (force (acc ||| b) fun u =>
        ((u ||| rest) &&& mask) == mask && fastSigns mask ws u)

theorem fastSigns_complete (mask : ℕ) (ws : List (ℕ × ℕ)) (acc : ℕ)
    (h : slowSigns mask ws acc = true) : fastSigns mask (cacheSigns ws).2 acc = true := by
  induction ws generalizing acc with
  | nil => exact h
  | cons w ws ih =>
    obtain ⟨a, b⟩ := w
    simp only [slowSigns, Bool.or_eq_true] at h
    simp only [cacheSigns, fastSigns, force_eq, cacheSigns_mask, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | h
    · exact Or.inl (Or.inr ⟨slowSigns_possible mask ws _ h, ih _ h⟩)
    · exact Or.inr ⟨slowSigns_possible mask ws _ h, ih _ h⟩

def fastPart (p : Problem) (ws : List ℕ) : Bool :=
  fastSigns p.pairMask (cacheSigns (polarityWords p ws)).2 0

theorem fastPart_complete (p : Problem) (hm : p.pairMask = maskN p.width) (ws : List ℕ)
    (h : partF p.offset p.width ws = true) : fastPart p ws = true := by
  apply fastSigns_complete
  rwa [slowSigns_eq p hm]

def admissible (p : Problem) (k : ℕ) (ws : List ℕ) : Bool :=
  decide (ws.length ≤ k + 1) &&
  (if ws.length == k + 1 then combine (forward p) ws == p.pairMask
   else if ws.length == k then
     combine (forward p) ws == p.pairMask || fastPart p ws
   else true)

def testCut (p : Problem) (k : ℕ) (next : List ℕ → Bool) (support : ℕ) (ws : List ℕ) : Bool :=
  support == p.pairMask && admissible p k ws && next ws

def useBinRelaxed (p : Problem) (k : ℕ) (ws : List ℕ) (next : List ℕ → Bool)
    (a b : ℕ) (rest : List ℕ) : Bool :=
  force (combine (differs p) rest) fun r =>
    ([a &&& b, a ||| b].any fun w => force w fun z =>
      clean p.mask z && !ws.contains z &&
        force (r ||| differs p z) fun d =>
          testCut p k next d (z :: rest) ||
          (rest.length < k &&
            (testCut p k next (d ||| differs p a) (z :: a :: rest) ||
             testCut p k next (d ||| differs p b) (z :: b :: rest))) ||
          (rest.length + 1 < k &&
            testCut p k next (d ||| differs p a ||| differs p b) (z :: a :: b :: rest)))

def useBinTight (p : Problem) (ws : List ℕ) (next : List ℕ → Bool)
    (a b : ℕ) (rest : List ℕ) : Bool :=
  force (combine (forward p) rest) fun r =>
    ([a &&& b, a ||| b].any fun w => force w fun z =>
      clean p.mask z && !ws.contains z &&
        (r ||| forward p z) == p.pairMask && next (z :: rest))

def useBin (p : Problem) (k : ℕ) (ws : List ℕ) (next : List ℕ → Bool)
    (a b : ℕ) (rest : List ℕ) : Bool :=
  if rest.length == k then useBinTight p ws next a b rest
  else useBinRelaxed p k ws next a b rest

def useNot (p : Problem) (k : ℕ) (ws : List ℕ) (next : List ℕ → Bool)
    (a : ℕ) (rest : List ℕ) : Bool :=
  force (p.mask ^^^ a) fun z =>
    clean p.mask z && !ws.contains z &&
      force (combine (differs p) rest ||| differs p z) fun d =>
        testCut p k next d (z :: rest) ||
        (rest.length < k && testCut p k next (d ||| differs p a) (z :: a :: rest))

def done (p : Problem) (ws : List ℕ) : Bool := ws == [p.goal]

def moves (p : Problem) (k : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  (pairs ws).any (fun (a, b, rest) => useBin p k ws next a b rest) ||
  (singles ws).any (fun (a, rest) => useNot p k ws next a rest)

def sortedInsert (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | a :: xs => if w ≤ a then w :: a :: xs else a :: sortedInsert w xs

theorem sortedInsert_perm (w : ℕ) (xs : List ℕ) : (sortedInsert w xs).Perm (w :: xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold sortedInsert
    split
    · rfl
    · exact (ih.cons a).trans (.swap _ _ _)

def ordered : List ℕ → List ℕ
  | [] => []
  | w :: ws => sortedInsert w (ordered ws)

theorem ordered_perm (ws : List ℕ) : (ordered ws).Perm ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact (sortedInsert_perm _ _).trans (ih.cons _)

theorem ordered_set (ws : List ℕ) : (ordered ws).toFinset = ws.toFinset := by
  ext a
  simpa using (ordered_perm ws).mem_iff (a := a)

def run (p : Problem) : ℕ → List ℕ → Bool
  | 0, ws => done p ws
  | k + 1, ws => done p ws || moves p k (fun w => run p k (ordered w)) ws

def start (p : Problem) (k : ℕ) (ws : List ℕ) : Bool :=
  testCut p k (run p k) (combine (differs p) ws) ws

theorem erase_filter {m g : ℕ} {k : ℕ} {s : Finset ℕ}
    (h : live (binary m) (unary m) g k s) :
    live bop (uopN m true) g k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, r, he, h⟩ | ⟨a, ha, z, hz, hf, r, he, h⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, (Finset.mem_filter.mp hz).1, hf, r, he, ih h⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, by simpa [uopN, uop] using (Finset.mem_filter.mp hz).1, hf, r, he, ih h⟩)

variable (p : Problem)

def Good : Prop :=
  p.pairMask = maskN p.width ∧
    ∀ pq ∈ prsOf p.offset p.width,
      (p.goal.testBit pq.1 = true ∧ p.goal.testBit pq.2 = false) ∧
      (p.mask.testBit pq.1 = true ∧ p.mask.testBit pq.2 = true)

theorem checks (h : Good p) {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (hl : live (binary p.mask) (unary p.mask) p.goal k ws.toFinset) :
    combine (differs p) ws = p.pairMask ∧ admissible p k ws = true := by
  have hl' := erase_filter hl
  have op : ∀ pq ∈ prsOf p.offset p.width, p.goal.testBit pq.1 = true ∧ p.goal.testBit pq.2 = false :=
    fun pq hpq => (h.2 pq hpq).1
  have mk : ∀ pq ∈ prsOf p.offset p.width, p.mask.testBit pq.1 = p.mask.testBit pq.2 :=
    fun pq hpq => ((h.2 pq hpq).2.1.trans (h.2 pq hpq).2.2.symm)
  have hD : ∀ pq ∈ prsOf p.offset p.width, Dpq pq p.goal := by
    intro pq hpq
    simp [Dpq, (op pq hpq).1, (op pq hpq).2]
  have card := live_card hl'
  rw [List.toFinset_card_of_nodup hn] at card
  refine ⟨differs_ok h.1 (sep_of_live p.goal p.mask _ true hD mk hl'), ?_⟩
  simp only [admissible, card, decide_true, Bool.true_and, beq_iff_eq]
  split
  · rename_i e
    exact beq_iff_eq.mpr (forward_ok h.1 (mon_of_live p.goal p.mask _ true op hn hl' (Or.inr e)))
  · split
    · rename_i e
      rw [Bool.or_eq_true]
      exact Or.inr (fastPart_complete p h.1 ws (part_of_live p.goal p.mask p.offset p.width true op
        (fun pq hpq => (h.2 pq hpq).2) hn hl' e))
    · rfl

theorem cut_test {k : ℕ} {next : List ℕ → Bool} {d : ℕ} {ws : List ℕ}
    (hc : d = combine (differs p) ws)
    (hs : combine (differs p) ws = p.pairMask ∧ admissible p k ws = true)
    (hr : next ws = true) : testCut p k next d ws = true := by
  simp [testCut, hc, hs.1, hs.2, hr]

theorem bin_complete {k a b z : ℕ} {ws rest kept : List ℕ} {next : List ℕ → Bool}
    (hop : z ∈ binary p.mask a b) (hf : z ∉ ws) (hk : kept ∈ keepChoices a b rest)
    (hlen : kept.length ≤ k) (hc : combine (differs p) (z :: kept) = p.pairMask ∧
      admissible p k (z :: kept) = true) (hr : next (z :: kept) = true) :
    useBin p k ws next a b rest = true := by
  have ⟨hz, hzclean⟩ := Finset.mem_filter.mp hop
  have hzmem : z ∈ [a &&& b, a ||| b] := by simpa [bop] using hz
  by_cases tight : rest.length = k
  · have eq : kept = rest := by
      simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp_all <;> omega
    subst kept
    have covered : combine (forward p) (z :: rest) = p.pairMask := by
      have hc' := hc.2
      unfold admissible at hc'
      simpa [tight] using hc'
    simp only [useBin, tight, beq_self_eq_true, ite_true, useBinTight, force_eq, List.any_eq_true]
    refine ⟨z, hzmem, ?_⟩
    simpa [hzclean, hf, hr, ← show combine (forward p) (z :: rest) =
      combine (forward p) rest ||| forward p z from rfl] using covered
  simp only [useBin, beq_iff_eq, ite_eq_right tight, useBinRelaxed, force_eq, List.any_eq_true]
  refine ⟨z, hzmem, ?_⟩
  have hn : ws.contains z = false := by simpa using hf
  simp only [hzclean, hn, Bool.not_false, Bool.true_and]
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  have eqs : ∀ v r, combine (differs p) (v :: r) = combine (differs p) r ||| differs p v := fun _ _ => rfl
  rcases hk with rfl | rfl | rfl | rfl
  · simp [cut_test p (eqs _ _).symm hc hr]
  · have e : rest.length < k := by simp at hlen; omega
    have h := cut_test p (d := combine (differs p) rest ||| differs p z ||| differs p a) (by simp only [eqs]; ac_rfl) hc hr
    simp [e, h]
  · have e : rest.length < k := by simp at hlen; omega
    have h := cut_test p (d := combine (differs p) rest ||| differs p z ||| differs p b) (by simp only [eqs]; ac_rfl) hc hr
    simp [e, h]
  · have e : rest.length + 1 < k := by simp at hlen; omega
    have h := cut_test p (d := combine (differs p) rest ||| differs p z ||| differs p a ||| differs p b) (by simp only [eqs]; ac_rfl) hc hr
    simp [e, h]

theorem not_complete {k a : ℕ} {ws rest kept : List ℕ} {next : List ℕ → Bool}
    (hop : p.mask ^^^ a ∈ unary p.mask a) (hf : p.mask ^^^ a ∉ ws)
    (hk : kept ∈ [rest, a :: rest]) (hlen : kept.length ≤ k)
    (hc : combine (differs p) ((p.mask ^^^ a) :: kept) = p.pairMask ∧
      admissible p k ((p.mask ^^^ a) :: kept) = true)
    (hr : next ((p.mask ^^^ a) :: kept) = true) : useNot p k ws next a rest = true := by
  have hzclean := (Finset.mem_filter.mp hop).2
  have hn : ws.contains (p.mask ^^^ a) = false := by simpa using hf
  simp only [useNot, force_eq, hzclean, hn, Bool.not_false, Bool.true_and]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have eqs : ∀ v r, combine (differs p) (v :: r) = combine (differs p) r ||| differs p v := fun _ _ => rfl
  rcases hk with rfl | rfl
  · simp [cut_test p (eqs _ _).symm hc hr]
  · have e : rest.length < k := by simp at hlen; omega
    have h := cut_test p (d := combine (differs p) rest ||| differs p (p.mask ^^^ a) ||| differs p a) (by simp only [eqs]; ac_rfl) hc hr
    simp [e, h]

theorem admissible_mono {k : ℕ} {ws : List ℕ} (h : admissible p k ws = true) :
    admissible p (k + 1) ws = true := by
  have bound : ws.length ≤ k + 1 := by
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have b : ws.length ≤ k + 1 + 1 := by omega
  have ne : ws.length ≠ k + 1 + 1 := by omega
  by_cases e : ws.length = k + 1
  · simp [admissible, e] at h
    simp [admissible, b, ne, e, h]
  · simp [admissible, b, ne, e]

theorem cut_mono {k : ℕ} {f g : List ℕ → Bool} {d : ℕ} {ws : List ℕ}
    (hg : ∀ w, f w = true → g w = true) (h : testCut p k f d ws = true) :
    testCut p (k + 1) g d ws = true := by
  simp only [testCut, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, admissible_mono p h.1.2⟩, hg _ h.2⟩

theorem forward_implies_differs (w i : ℕ) :
    (forward p w).testBit i = true → (differs p w).testBit i = true := by
  simp only [forward, differs, Nat.testBit_and, Nat.testBit_xor]
  generalize (p.pairMask.testBit i) = c
  generalize ((w >>> p.offset).testBit i) = a
  generalize ((w >>> (p.offset + p.width)).testBit i) = b
  cases a <;> cases b <;> cases c <;> decide

theorem forward_differs (ws : List ℕ) (h : combine (forward p) ws = p.pairMask) :
    combine (differs p) ws = p.pairMask := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  constructor
  · simp only [combine, foldr_or_testBit, List.any_eq_true, differs, Nat.testBit_and, Bool.and_eq_true]
    rintro ⟨_, _, _, e⟩
    exact e
  · intro e
    have hh : (combine (forward p) ws).testBit i = true := h ▸ e
    simp only [combine, foldr_or_testBit, List.any_eq_true] at hh ⊢
    obtain ⟨w, hw, hw'⟩ := hh
    exact ⟨w, hw, forward_implies_differs p w i hw'⟩

theorem bin_mono {k : ℕ} {f g : List ℕ → Bool}
    (hg : ∀ w, f w = true → g w = true) {ws r : List ℕ} {a b : ℕ}
    (h : useBin p k ws f a b r = true) : useBin p (k + 1) ws g a b r = true := by
  have mono := @cut_mono p k f g
  by_cases e : r.length = k
  · have e' : r.length ≠ k + 1 := by omega
    simp only [useBin, beq_iff_eq, ite_eq_left e, ite_eq_right e', useBinTight, useBinRelaxed,
      force_eq, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    obtain ⟨z, hz, ⟨⟨hc, hf⟩, hfor⟩, h⟩ := h
    have hov : combine (forward p) (z :: r) = p.pairMask := by
      simpa only [combine, List.foldr_cons, beq_iff_eq] using hfor
    have ha : admissible p k (z :: r) = true := by
      simp [admissible, e, hov]
    refine ⟨z, hz, ⟨hc, hf⟩, Or.inl (Or.inl (mono hg ?_))⟩
    exact cut_test p rfl ⟨forward_differs p _ hov, ha⟩ h
  · by_cases e' : r.length = k + 1
    · simp only [useBin, beq_iff_eq, ite_eq_right e, ite_eq_left e', useBinTight, useBinRelaxed,
        force_eq, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨z, hz, hc, (h | ⟨l, _⟩) | ⟨l, _⟩⟩ := h
      · have h' := h
        simp only [testCut, Bool.and_eq_true, admissible, decide_eq_true_eq, List.length_cons] at h'
        omega
      · omega
      · omega
    · simp only [useBin, beq_iff_eq, ite_eq_right e, ite_eq_right e', useBinRelaxed, force_eq, List.any_eq_true,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨z, hz, hc, h⟩ := h
      refine ⟨z, hz, hc, ?_⟩
      rcases h with (h | ⟨hl, h | h⟩) | ⟨hl, h⟩
      · exact Or.inl (Or.inl (mono hg h))
      · exact Or.inl (Or.inr ⟨by omega, Or.inl (mono hg h)⟩)
      · exact Or.inl (Or.inr ⟨by omega, Or.inr (mono hg h)⟩)
      · exact Or.inr ⟨by omega, mono hg h⟩

theorem moves_mono {k : ℕ} {f g : List ℕ → Bool}
    (hg : ∀ w, f w = true → g w = true) {ws : List ℕ} (h : moves p k f ws = true) :
    moves p (k + 1) g ws = true := by
  have mono := @cut_mono p k f g
  simp only [moves, useNot, force_eq, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨a,b,r⟩, hm, h⟩ | ⟨⟨a,r⟩, hm, h, h'⟩
  · exact Or.inl ⟨(a,b,r), hm, bin_mono p hg h⟩
  · right
    refine ⟨(a,r), hm, h, ?_⟩
    rcases h' with h' | ⟨hl, h'⟩
    · exact Or.inl (mono hg h')
    · exact Or.inr ⟨by omega, mono hg h'⟩

theorem run_mono : ∀ k ws, run p k ws = true → run p (k + 1) ws = true := by
  intro k
  induction k with
  | zero => intro ws h; simp [run] at h ⊢; exact Or.inl h
  | succ k ih =>
    intro ws h
    simp only [run, Bool.or_eq_true] at h ⊢
    exact h.imp_right (moves_mono p (fun w => ih (ordered w)))

theorem run_complete (h : Good p) : ∀ k (ws : List ℕ), ws.Nodup →
    live (binary p.mask) (unary p.mask) p.goal k ws.toFinset → run p k ws = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn hl
    simp [run, done, singleton_list hn hl]
  | succ k ih =>
    intro ws hn hl
    rcases hl with skip | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, needed, hs, tail⟩
    · exact run_mono p k ws (ih ws hn skip)
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have hf : z ∉ ws := fun hw => hout (List.mem_toFinset.mpr hw)
      have go {a b : ℕ} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ binary p.mask a b) :
          useBin p k ws (fun w => run p k (ordered w)) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
        have hn' : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live (binary p.mask) (unary p.mask) p.goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hlen := live_card hl'
        rw [List.toFinset_card_of_nodup hn', List.length_cons] at hlen
        exact bin_complete p hop hf hk (by omega) (checks p h hn' hl') (ih _ ((ordered_perm _).nodup_iff.mpr hn') (by rw [ordered_set]; exact hl'))
      simp only [run, moves, Bool.or_eq_true, List.any_eq_true]
      rcases hm with direct | swap
      · exact Or.inr (Or.inl ⟨(a, b, r), direct, go hp hs hz⟩)
      · exact Or.inr (Or.inl ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _))
          (by rw [hs, Finset.insert_comm]) (by simpa [binary, bop_comm b a] using hz)⟩)
    · have eq : z = p.mask ^^^ a := by
        simpa [uop] using (Finset.mem_filter.mp hz).1
      subst z
      obtain ⟨r, hm, hp⟩ := pick_one (List.mem_toFinset.mp ha)
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 hp hn hs
      have hn' : ((p.mask ^^^ a) :: kept).Nodup := by
        refine List.nodup_cons.mpr ⟨fun hu => hout ?_, hnk⟩
        rw [hs]
        exact Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu)
      have hl' : live (binary p.mask) (unary p.mask) p.goal k ((p.mask ^^^ a) :: kept).toFinset := by
        simpa [hfin] using tail
      have hlen := live_card hl'
      rw [List.toFinset_card_of_nodup hn', List.length_cons] at hlen
      simp only [run, moves, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr (Or.inr ⟨(a, r), hm, not_complete p hz
        (fun hu => hout (List.mem_toFinset.mpr hu)) hk (by omega)
        (checks p h hn' hl') (ih _ ((ordered_perm _).nodup_iff.mpr hn') (by rw [ordered_set]; exact hl'))⟩)

def select (b : Bool) (ws : List ℕ) : List (List ℕ) := if b then [ws] else []

theorem any_select (b : Bool) (ws : List ℕ) (f : List ℕ → Bool) :
    (select b ws).any f = (b && f ws) := by
  cases b <;> simp [select]

def forceList (x : ℕ) (f : ℕ → List (List ℕ)) : List (List ℕ) :=
  match Nat.succ x with
  | 0 => f 0
  | Nat.succ y => f y

theorem any_force (x : ℕ) (f : ℕ → List (List ℕ)) (g : List ℕ → Bool) :
    (forceList x f).any g = force x (fun y => (f y).any g) := rfl

def push (p : Problem) (k : ℕ) (d : ℕ) (ws : List ℕ) : List (List ℕ) :=
  select (d == p.pairMask && admissible p k ws) ws

def forceNat {α : Type} (x : ℕ) (next : ℕ → α) : α :=
  match Nat.succ x with
  | 0 => next 0
  | Nat.succ y => next y

theorem forceNat_eq {α : Type} (x : ℕ) (next : ℕ → α) :
    forceNat x next = next x := rfl

abbrev Coverage := ℕ × ℕ

def addCoverage (a b : Coverage) : Coverage :=
  (a.1 ||| b.1, a.2 ||| b.2)

def covered (p : Problem) (ws : List ℕ) : Coverage :=
  (combine (differs p) ws, combine (forward p) ws)

theorem covered_cons (p : Problem) (a : ℕ) (xs : List ℕ) :
    covered p (a :: xs) = addCoverage (covered p xs) (covered p [a]) := by
  simp [covered, combine, addCoverage]

theorem cover_step (a b c : Coverage) :
    addCoverage (addCoverage a b) c = addCoverage a (addCoverage c b) := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  obtain ⟨c, c'⟩ := c
  simp only [addCoverage, Prod.mk.injEq]
  constructor <;> ac_rfl

def forceCoverage {α : Type} (c : Coverage) (next : Coverage → α) : α :=
  forceNat c.1 fun a => forceNat c.2 fun b => next (a, b)

theorem forceCoverage_eq {α : Type} (c : Coverage) (next : Coverage → α) :
    forceCoverage c next = next c := rfl

structure CoverageRow where
  word : ℕ
  own : Coverage
  after : Coverage
  tail : List ℕ

def scanRows (p : Problem) (ws : List ℕ) : Coverage × List CoverageRow :=
  match ws with
  | [] => ((0, 0), [])
  | a :: rest =>
    match scanRows p rest with
    | (tailCover, rows) =>
      forceCoverage (covered p [a]) fun own =>
        forceCoverage (addCoverage tailCover own) fun total =>
          (total, ⟨a, own, tailCover, rest⟩ :: rows)

theorem scanRows_first (p : Problem) (ws : List ℕ) : (scanRows p ws).1 = covered p ws := by
  induction ws with
  | nil => rfl
  | cons a xs ih =>
    simp only [scanRows, forceCoverage_eq, ih]
    exact (covered_cons p a xs).symm

theorem scanRows_more (p : Problem) (a : ℕ) (xs : List ℕ) :
    (scanRows p (a :: xs)).2 =
      ⟨a, covered p [a], covered p xs, xs⟩ :: (scanRows p xs).2 := by
  simp only [scanRows, forceCoverage_eq, scanRows_first]

def scanOne {α : Type} (f : ℕ → List ℕ → Coverage → List α) :
    List CoverageRow → (List ℕ → List ℕ) → Coverage → List α
  | [], _, _ => []
  | row :: rest, prepend, acc =>
    forceCoverage (addCoverage acc row.after) (f row.word (prepend row.tail)) ++
    forceCoverage (addCoverage acc row.own) fun next =>
      scanOne f rest (fun xs => prepend (row.word :: xs)) next

theorem scanOne_eq {α : Type} (p : Problem) (f : ℕ → List ℕ → Coverage → List α) (xs : List ℕ)
    (prepend : List ℕ → List ℕ) (acc : Coverage) :
    scanOne f (scanRows p xs).2 prepend acc =
      (singles xs).flatMap (fun (a, rest) => f a (prepend rest) (addCoverage acc (covered p rest))) := by
  induction xs generalizing prepend acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [scanRows_more, scanOne, forceCoverage_eq, singles, List.flatMap_cons, List.flatMap_map, ih]
    congr 1
    apply List.flatMap_congr
    intro x _
    rcases x with ⟨b, r⟩
    simp only [Function.comp_apply]
    rw [covered_cons p a r, cover_step]

def scanTwo {α : Type} (f : ℕ → ℕ → List ℕ → Coverage → List α) :
    List CoverageRow → (List ℕ → List ℕ) → Coverage → List α
  | [], _, _ => []
  | row :: rest, prepend, acc =>
    scanOne (f row.word) rest prepend acc ++
    forceCoverage (addCoverage acc row.own) fun next =>
      scanTwo f rest (fun xs => prepend (row.word :: xs)) next

theorem scanTwo_eq {α : Type} (p : Problem) (f : ℕ → ℕ → List ℕ → Coverage → List α) (xs : List ℕ)
    (prepend : List ℕ → List ℕ) (acc : Coverage) :
    scanTwo f (scanRows p xs).2 prepend acc =
      (pairs xs).flatMap (fun (a, b, rest) => f a b (prepend rest) (addCoverage acc (covered p rest))) := by
  induction xs generalizing prepend acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [scanRows_more, scanTwo, forceCoverage_eq, pairs, List.flatMap_append,
      List.flatMap_map, scanOne_eq, ih]
    congr 1
    apply List.flatMap_congr
    intro x _
    rcases x with ⟨b, c, r⟩
    simp only [Function.comp_apply]
    rw [covered_cons p a r, cover_step]

def binStates (p : Problem) (k : ℕ) (ws : List ℕ) (a b : ℕ) (rest : List ℕ) (cov : Coverage) : List (List ℕ) :=
  if rest.length == k then
    forceList cov.2 fun r =>
      [a &&& b, a ||| b].flatMap fun w => forceList w fun z =>
        select (clean p.mask z && !ws.contains z && (r ||| forward p z) == p.pairMask) (z :: rest)
  else
    forceList cov.1 fun r =>
      [a &&& b, a ||| b].flatMap fun w => forceList w fun z =>
        if clean p.mask z && !ws.contains z then
          forceList (r ||| differs p z) fun d =>
            push p k d (z :: rest) ++
            (if rest.length < k then
              push p k (d ||| differs p a) (z :: a :: rest) ++
              push p k (d ||| differs p b) (z :: b :: rest) else []) ++
            (if rest.length + 1 < k then
              push p k (d ||| differs p a ||| differs p b) (z :: a :: b :: rest) else [])
        else []

def notStates (p : Problem) (k : ℕ) (ws : List ℕ) (a : ℕ) (rest : List ℕ) (cov : Coverage) : List (List ℕ) :=
  forceList (p.mask ^^^ a) fun z =>
    if clean p.mask z && !ws.contains z then
      forceList (cov.1 ||| differs p z) fun d =>
        push p k d (z :: rest) ++
        (if rest.length < k then push p k (d ||| differs p a) (z :: a :: rest) else [])
    else []

def children (p : Problem) (k : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let rows := (scanRows p ws).2
  scanTwo (binStates p k ws) rows id (0, 0) ++
  scanOne (notStates p k ws) rows id (0, 0)

theorem any_if (g : List ℕ → Bool) (c : Bool) (l : List (List ℕ)) :
    (if c then l else []).any g = (c && l.any g) := by cases c <;> simp

theorem any_if_prop (g : List ℕ → Bool) (c : Prop) [Decidable c] (l : List (List ℕ)) :
    (if c then l else []).any g = (decide c && l.any g) := by by_cases h : c <;> simp [h]

theorem any_bin (p : Problem) (k : ℕ) (ws : List ℕ) (a b : ℕ) (rest : List ℕ) (g : List ℕ → Bool) :
    (binStates p k ws a b rest (covered p rest)).any g = useBin p k ws g a b rest := by
  unfold binStates useBin
  split
  · simp only [useBinTight, covered, any_force, force_eq, List.any_flatMap, any_select, Bool.and_assoc]
  · simp only [useBinRelaxed, covered, any_force, force_eq, List.any_flatMap, any_if_prop, push, any_select,
      List.any_append, testCut, Bool.decide_eq_true, Bool.and_or_distrib_left, Bool.or_assoc]

theorem any_not (p : Problem) (k : ℕ) (ws : List ℕ) (a : ℕ) (rest : List ℕ) (g : List ℕ → Bool) :
    (notStates p k ws a rest (covered p rest)).any g = useNot p k ws g a rest := by
  simp only [notStates, useNot, covered, any_force, force_eq, any_if_prop, push, any_select, List.any_append, testCut, Bool.decide_eq_true]

theorem any_children (p : Problem) (k : ℕ) (ws : List ℕ) (g : List ℕ → Bool) :
    (children p k ws).any g = moves p k g ws := by
  simp only [children, scanOne_eq, scanTwo_eq, id_eq, addCoverage, Nat.zero_or,
    Prod.eta, moves, List.any_append, List.any_flatMap]
  congr 2
  · funext e; obtain ⟨a, b, r⟩ := e; exact any_bin p k ws a b r g
  · funext e; obtain ⟨a, r⟩ := e; exact any_not p k ws a r g

def materialize {α β : Type} : List α → (List α → β) → β
  | [], next => next []
  | x :: xs, next => materialize xs (fun ys => next (x :: ys))

theorem materialize_eq {α β : Type} (xs : List α) (next : List α → β) :
    materialize xs next = next xs := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih => exact ih (fun ys => next (x :: ys))

def wordKey (ws : List ℕ) : ℕ :=
  ws.foldl (fun h w => (h * 16777619 + (w &&& 33554431)) &&& 4294967295) 0

def tag : List (List ℕ) → List (ℕ × List ℕ)
  | [] => []
  | w :: ws => materialize w fun v => forceNat (wordKey v) fun h => (h, v) :: tag ws

theorem tag_eq (xs : List (List ℕ)) : tag xs = xs.map (fun w => (wordKey w, w)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [tag, materialize_eq, forceNat_eq, ih, List.map_cons]

def squash : List (ℕ × List ℕ) → List (List ℕ)
  | [] => []
  | [(_, x)] => [x]
  | (u, x) :: (v, y) :: rest =>
    if u == v && x == y then squash ((v, y) :: rest)
    else x :: squash ((v, y) :: rest)

theorem mem_squash (l : List (ℕ × List ℕ)) (q : ℕ × List ℕ) (h : q ∈ l) : q.2 ∈ squash l := by
  fun_induction squash
  case case1 => simp at h
  case case2 => rcases List.mem_singleton.mp h with rfl; simp
  case case3 =>
    rename_i u x v y rest e ih
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    apply ih
    simpa only [List.mem_cons, or_self_left] using h
  case case4 =>
    rename_i u x v y rest e ih
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

def combineSorted {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, a :: xs, b :: ys =>
    if le a b then a :: combineSorted le k xs (b :: ys)
    else b :: combineSorted le k (a :: xs) ys

theorem combineSorted_mem {α : Type} (le : α → α → Bool) (k : ℕ) (xs ys : List α) (a : α)
    (h : a ∈ xs ∨ a ∈ ys) : a ∈ combineSorted le k xs ys := by
  induction k generalizing xs ys with
  | zero => exact List.mem_append.mpr h
  | succ k ih =>
    cases xs with
    | nil => simpa [combineSorted] using h
    | cons x xs =>
      cases ys with
      | nil => simpa [combineSorted] using h
      | cons y ys =>
        unfold combineSorted
        split <;> simp only [List.mem_cons] at h ⊢
        · rcases h with (rfl | h) | h
          · exact Or.inl rfl
          · exact Or.inr (ih _ _ (Or.inl h))
          · exact Or.inr (ih _ _ (Or.inr (List.mem_cons.mpr h)))
        · rcases h with h | (rfl | h)
          · exact Or.inr (ih _ _ (Or.inl (List.mem_cons.mpr h)))
          · exact Or.inl rfl
          · exact Or.inr (ih _ _ (Or.inr h))

def sortBounded {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, xs => xs
  | k + 1, xs => match xs with
    | [] => []
    | [a] => [a]
    | _ :: _ :: _ =>
      let n := xs.length
      let l := sortBounded le k (xs.take (n / 2))
      let r := sortBounded le k (xs.drop (n / 2))
      combineSorted le n l r

theorem sortBounded_mem {α : Type} (le : α → α → Bool) (k : ℕ) (xs : List α) (a : α)
    (h : a ∈ xs) : a ∈ sortBounded le k xs := by
  induction k generalizing xs with
  | zero => exact h
  | succ k ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact h
    · exact h
    · unfold sortBounded
      apply combineSorted_mem
      have e := List.take_append_drop ((x :: y :: ys).length / 2) (x :: y :: ys)
      have h' := List.mem_append.mp (e.symm ▸ h)
      exact h'.imp (ih _) (ih _)

def unique (xs : List (List ℕ)) : List (List ℕ) :=
  materialize (tag xs) fun keys => squash (sortBounded (fun a b => a.1 ≤ b.1) 32 keys)

theorem mem_unique (xs : List (List ℕ)) (ws : List ℕ) (h : ws ∈ xs) :
    ws ∈ unique xs := by
  simp only [unique, materialize_eq, tag_eq]
  apply mem_squash _ (wordKey ws, ws)
  exact sortBounded_mem _ _ _ _ (List.mem_map.mpr ⟨ws, h, rfl⟩)

def layer (p : Problem) (k : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  unique (xs.flatMap fun ws => (children p k ws).map ordered)

def batch (p : Problem) : ℕ → List (List ℕ) → Bool
  | 0, xs => xs.any (done p)
  | k + 1, xs => xs.any (done p) || materialize (layer p k xs) (batch p k)

theorem batch_complete (p : Problem) : ∀ k xs ws, ws ∈ xs → run p k ws = true → batch p k xs = true := by
  intro k
  induction k with
  | zero =>
    intro xs ws hw hr
    exact List.any_eq_true.mpr ⟨ws, hw, hr⟩
  | succ k ih =>
    intro xs ws hw hr
    simp only [run, Bool.or_eq_true] at hr
    rw [batch, materialize_eq, Bool.or_eq_true]
    rcases hr with hd | hm
    · exact Or.inl (List.any_eq_true.mpr ⟨ws, hw, hd⟩)
    · right
      rw [← any_children] at hm
      obtain ⟨c, hc, hrun⟩ := List.any_eq_true.mp hm
      apply ih _ (ordered c) _ hrun
      apply mem_unique
      exact List.mem_flatMap.mpr ⟨ws, hw, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

def viable (p : Problem) (k : ℕ) (l : List ℕ) : Bool :=
  combine (differs p) l == p.pairMask && admissible p k l

def rejected (p : Problem) (k : ℕ) (ws : List ℕ) : Bool := !run p k ws

theorem batch_reject (p : Problem) (k : ℕ) (xs : List (List ℕ))
    (h : batch p k xs = false) : xs.all (rejected p k) = true := by
  apply List.all_eq_true.mpr
  intro ws hw
  cases e : run p k ws
  · simp [rejected, e]
  have hn := batch_complete p k _ ws hw e
  rw [h] at hn
  contradiction

theorem split_reject (p : Problem) (k : ℕ) (xs : List (List ℕ))
    (doneNone : xs.any (done p) = false)
    (down : (layer p k xs).all (rejected p k) = true) :
    xs.all (rejected p (k + 1)) = true := by
  apply List.all_eq_true.mpr
  intro ws hw
  have hd := Bool.eq_false_of_not_eq_true (List.any_eq_false.mp doneNone ws hw)
  unfold rejected
  rw [run, hd, Bool.false_or, ← any_children]
  have hc : (children p k ws).any (fun w => run p k (ordered w)) = false := by
    apply List.any_eq_false.mpr
    intro c hc
    have hw' : ordered c ∈ layer p k xs := by
      apply mem_unique
      exact List.mem_flatMap.mpr ⟨ws, hw, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    simpa [rejected] using List.all_eq_true.mp down (ordered c) hw'
  simp [hc]

theorem filter_reject (p : Problem) (k : ℕ) (xs : List (List ℕ))
    (h : (xs.filter (viable p k)).all (rejected p k) = true) :
    xs.all (fun ws => !start p k ws) = true := by
  apply List.all_eq_true.mpr
  intro ws hw
  cases e : start p k ws
  · decide
  have hs : viable p k ws = true ∧ run p k ws = true := by
    simpa only [start, testCut, viable, Bool.and_eq_true] using e
  have hn := List.all_eq_true.mp h ws (List.mem_filter.mpr ⟨hw, hs.1⟩)
  simp [rejected, hs.2] at hn

end Search

theorem rows_eval {n m : ℕ} (A : Fin n → Fin m → Bool) (ex : List (Fin n × Fin m)) (C : Circuit)
    (hr : Represents A C) : (rowsOf n m ex).map (fun x => C.eval x) = goalOf A ex := by
  simp only [rowsOf, goalOf, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · congr 1
    funext u
    apply List.map_congr_left
    intro v _
    exact hr u v
  · apply List.map_congr_left
    intro q _
    exact hr q.1 q.2

theorem refute {n m : ℕ} (A : Fin n → Fin m → Bool) (k : ℕ) (ex : List (Fin n × Fin m))
    (p : Search.Problem) (init : List ℕ)
    (hG : Search.Good p)
    (hgoal : enc (goalOf A ex) = p.goal)
    (hmask : maskN (rowsOf n m ex).length = p.mask)
    (hclean : clean p.mask p.goal = true)
    (hinit : ((List.range (n + m)).all (fun i => init.contains (beh (rowsOf n m ex) i))) = true)
    (hbound : init.all (fun w => decide (w < 2 ^ (rowsOf n m ex).length)) = true)
    (hnd : init.Nodup)
    (hsearch : init.sublists.all (fun l => !Search.start p k l) = true)
    (C : Circuit) (hF : FanInTwo C) (hs : C.size ≤ k) (hr : Represents A C) : False := by
  let X := rowsOf n m ex
  have hl := rows_len n m ex
  have hfin : beh (stepAll C.gates X) C.output = p.goal := by
    rw [← hgoal, ← rows_eval A ex C hr, beh, stepAll_eq, List.map_map]
    rfl
  have hinv : ∀ i, clean (maskN X.length) (beh X i) = true → beh X i ∈ init.toFinset := by
    intro i hc
    by_cases h : i < n + m
    · simpa using (List.all_eq_true.mp hinit i (List.mem_range.mpr h))
    · rw [beh_beyond hl (Nat.le_of_not_lt h)] at hc
      simp [clean] at hc
  have bound : ∀ w ∈ init.toFinset, w < 2 ^ X.length := by
    intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp hbound w (List.mem_toFinset.mp hw))
  have hb := to_build_clean X.length p.goal C.gates hF (hmask.symm ▸ hclean)
    (n + m) X init.toFinset hl rfl bound hinv C.output hfin
  rw [show maskN X.length = p.mask from hmask] at hb
  obtain ⟨S, hS, hlive⟩ := compress (build_mono hb k hs)
  let l := init.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ init.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have liveL := hl_fs ▸ hlive
  have hc := Search.cut_test p rfl (Search.checks p hG hl_nd liveL)
    (Search.run_complete p hG k l hl_nd liveL)
  have hf := List.all_eq_true.mp hsearch l hl_sub
  change (!Search.start p k l) = true at hf
  change Search.start p k l = true at hc
  rw [hc] at hf
  exact Bool.noConfusion hf

theorem allChunks {α : Type} (f : α → Bool) (xs : List α) (n : ℕ)
    (h : (xs.take n).all f = true) (t : (xs.drop n).all f = true) : xs.all f = true := by
  rw [← List.take_append_drop n xs, List.all_append, h, t]
  rfl

def prob : Search.Problem := ⟨2923003274661805836407369665432566039311841135682, 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924671, 25, 136, 87112285931760246646623899502532662132735⟩
def initial : List ℕ := [29140255705893457833947522074048294832353910423163861898171351649064121347530106601503, 466244091294295325343160353184772717317662566770621790370741626385026517946467755230176, 3481289214997405095895597303779636289305213831887309368101547380528507403040961010367488, 27850313719979240767164778430237090314441710655098645085995750381776966975937629658251264, 33025623133345918878473858350588067476667787446827435463154515361875834222448905061409, 35807546211401880986354715124590544689996485127983753500472966809814749302217753812338754, 64221238208361728604975812314925902037863704717930233248535289108915473004255141920116868, 9083989045383853922102574214549988442408715323554864489695733582197969720089995026637064, 145483697953529951351244135538755246893687976251326352655350412153007594609631748608770576, 222802509759833926137318227441896722515536608244062291223151345428958097452144499742474240]
def extraRows : List (Fin 5 × Fin 5) := [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4), (0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 4)]
def roots : List (List ℕ) := initial.sublists.filter (Search.viable prob 9)

def left1 : List (List ℕ) := roots.take 11
def right1 : List (List ℕ) := roots.drop 11

def left2 : List (List ℕ) := left1.take 5
def right2 : List (List ℕ) := left1.drop 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject3 : left2.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left4 : List (List ℕ) := right2.take 3
def right4 : List (List ℕ) := right2.drop 3

def left5 : List (List ℕ) := left4.take 1
def right5 : List (List ℕ) := left4.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject6 : left5.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left7 : List (List ℕ) := right5.take 1
def right7 : List (List ℕ) := right5.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject8 : left7.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def layer9 : List (List ℕ) := Search.layer prob 8 right7

def left10 : List (List ℕ) := layer9.take 19
def right10 : List (List ℕ) := layer9.drop 19

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject11 : left10.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject12 : right10.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject10 : layer9.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) layer9 19 reject11 reject12

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject9 : right7.all (Search.rejected prob 9) = true :=
  Search.split_reject prob 8 right7 (by decide +kernel) reject10

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject7 : right5.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right5 1 reject8 reject9

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject5 : left4.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) left4 1 reject6 reject7

def left13 : List (List ℕ) := right4.take 1
def right13 : List (List ℕ) := right4.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject14 : left13.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left15 : List (List ℕ) := right13.take 1
def right15 : List (List ℕ) := right13.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject16 : left15.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def layer17 : List (List ℕ) := Search.layer prob 8 right15

def left18 : List (List ℕ) := layer17.take 26
def right18 : List (List ℕ) := layer17.drop 26

def left19 : List (List ℕ) := left18.take 17
def right19 : List (List ℕ) := left18.drop 17

def left20 : List (List ℕ) := left19.take 8
def right20 : List (List ℕ) := left19.drop 8

def left21 : List (List ℕ) := left20.take 7
def right21 : List (List ℕ) := left20.drop 7

def left22 : List (List ℕ) := left21.take 3
def right22 : List (List ℕ) := left21.drop 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject23 : left22.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def left24 : List (List ℕ) := right22.take 2
def right24 : List (List ℕ) := right22.drop 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject25 : left24.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def left26 : List (List ℕ) := right24.take 1
def right26 : List (List ℕ) := right24.drop 1

def layer27 : List (List ℕ) := Search.layer prob 7 left26

def left28 : List (List ℕ) := layer27.take 7
def right28 : List (List ℕ) := layer27.drop 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject29 : left28.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject30 : right28.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject28 : layer27.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer27 7 reject29 reject30

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject27 : left26.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 left26 (by decide +kernel) reject28

def layer31 : List (List ℕ) := Search.layer prob 7 right26

def left32 : List (List ℕ) := layer31.take 18
def right32 : List (List ℕ) := layer31.drop 18

def left33 : List (List ℕ) := left32.take 9
def right33 : List (List ℕ) := left32.drop 9

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject34 : left33.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject35 : right33.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject33 : left32.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left32 9 reject34 reject35

def left36 : List (List ℕ) := right32.take 8
def right36 : List (List ℕ) := right32.drop 8

def left37 : List (List ℕ) := left36.take 5
def right37 : List (List ℕ) := left36.drop 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject38 : left37.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject39 : right37.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject37 : left36.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left36 5 reject38 reject39

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject40 : right36.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject36 : right32.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) right32 8 reject37 reject40

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject32 : layer31.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer31 18 reject33 reject36

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject31 : right26.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right26 (by decide +kernel) reject32

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject26 : right24.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right24 1 reject27 reject31

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject24 : right22.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right22 2 reject25 reject26

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject22 : left21.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left21 3 reject23 reject24

def layer41 : List (List ℕ) := Search.layer prob 7 right21

def left42 : List (List ℕ) := layer41.take 13
def right42 : List (List ℕ) := layer41.drop 13

def left43 : List (List ℕ) := left42.take 8
def right43 : List (List ℕ) := left42.drop 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject44 : left43.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject45 : right43.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject43 : left42.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left42 8 reject44 reject45

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject46 : right42.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject42 : layer41.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer41 13 reject43 reject46

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject41 : right21.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right21 (by decide +kernel) reject42

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject21 : left20.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left20 7 reject22 reject41

def left47 : List (List ℕ) := right20.take 4
def right47 : List (List ℕ) := right20.drop 4

def left48 : List (List ℕ) := left47.take 2
def right48 : List (List ℕ) := left47.drop 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject49 : left48.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def left50 : List (List ℕ) := right48.take 1
def right50 : List (List ℕ) := right48.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject51 : left50.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def layer52 : List (List ℕ) := Search.layer prob 7 right50

def left53 : List (List ℕ) := layer52.take 12
def right53 : List (List ℕ) := layer52.drop 12

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject54 : left53.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject55 : right53.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject53 : layer52.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer52 12 reject54 reject55

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject52 : right50.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right50 (by decide +kernel) reject53

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject50 : right48.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right48 1 reject51 reject52

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject48 : left47.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left47 2 reject49 reject50

def left56 : List (List ℕ) := right47.take 4
def right56 : List (List ℕ) := right47.drop 4

def left57 : List (List ℕ) := left56.take 2
def right57 : List (List ℕ) := left56.drop 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject58 : left57.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject59 : right57.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject57 : left56.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left56 2 reject58 reject59

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject60 : right56.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject56 : right47.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right47 4 reject57 reject60

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject47 : right20.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right20 4 reject48 reject56

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject20 : left19.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left19 8 reject21 reject47

def left61 : List (List ℕ) := right19.take 5
def right61 : List (List ℕ) := right19.drop 5

def left62 : List (List ℕ) := left61.take 2
def right62 : List (List ℕ) := left61.drop 2

def left63 : List (List ℕ) := left62.take 1
def right63 : List (List ℕ) := left62.drop 1

def layer64 : List (List ℕ) := Search.layer prob 7 left63

def left65 : List (List ℕ) := layer64.take 10
def right65 : List (List ℕ) := layer64.drop 10

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject66 : left65.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject67 : right65.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject65 : layer64.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer64 10 reject66 reject67

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject64 : left63.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 left63 (by decide +kernel) reject65

def layer68 : List (List ℕ) := Search.layer prob 7 right63

def left69 : List (List ℕ) := layer68.take 15
def right69 : List (List ℕ) := layer68.drop 15

def left70 : List (List ℕ) := left69.take 9
def right70 : List (List ℕ) := left69.drop 9

def left71 : List (List ℕ) := left70.take 6
def right71 : List (List ℕ) := left70.drop 6

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject72 : left71.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject73 : right71.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject71 : left70.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left70 6 reject72 reject73

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject74 : right70.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject70 : left69.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left69 9 reject71 reject74

def left75 : List (List ℕ) := right69.take 6
def right75 : List (List ℕ) := right69.drop 6

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject76 : left75.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject77 : right75.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject75 : right69.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) right69 6 reject76 reject77

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject69 : layer68.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer68 15 reject70 reject75

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject68 : right63.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right63 (by decide +kernel) reject69

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject63 : left62.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left62 1 reject64 reject68

def left78 : List (List ℕ) := right62.take 2
def right78 : List (List ℕ) := right62.drop 2

def left79 : List (List ℕ) := left78.take 1
def right79 : List (List ℕ) := left78.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject80 : left79.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject81 : right79.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject79 : left78.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left78 1 reject80 reject81

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject82 : right78.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject78 : right62.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right62 2 reject79 reject82

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject62 : left61.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left61 2 reject63 reject78

def left83 : List (List ℕ) := right61.take 2
def right83 : List (List ℕ) := right61.drop 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject84 : left83.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def left85 : List (List ℕ) := right83.take 1
def right85 : List (List ℕ) := right83.drop 1

def layer86 : List (List ℕ) := Search.layer prob 7 left85

def left87 : List (List ℕ) := layer86.take 12
def right87 : List (List ℕ) := layer86.drop 12

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject88 : left87.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject89 : right87.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject87 : layer86.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer86 12 reject88 reject89

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject86 : left85.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 left85 (by decide +kernel) reject87

def layer90 : List (List ℕ) := Search.layer prob 7 right85

def left91 : List (List ℕ) := layer90.take 20
def right91 : List (List ℕ) := layer90.drop 20

def left92 : List (List ℕ) := left91.take 11
def right92 : List (List ℕ) := left91.drop 11

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject93 : left92.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject94 : right92.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject92 : left91.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left91 11 reject93 reject94

def left95 : List (List ℕ) := right91.take 6
def right95 : List (List ℕ) := right91.drop 6

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject96 : left95.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject97 : right95.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject95 : right91.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) right91 6 reject96 reject97

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject91 : layer90.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer90 20 reject92 reject95

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject90 : right85.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right85 (by decide +kernel) reject91

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject85 : right83.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right83 1 reject86 reject90

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject83 : right61.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right61 2 reject84 reject85

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject61 : right19.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right19 5 reject62 reject83

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject19 : left18.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left18 17 reject20 reject61

def left98 : List (List ℕ) := right18.take 9
def right98 : List (List ℕ) := right18.drop 9

def left99 : List (List ℕ) := left98.take 5
def right99 : List (List ℕ) := left98.drop 5

def left100 : List (List ℕ) := left99.take 4
def right100 : List (List ℕ) := left99.drop 4

def left101 : List (List ℕ) := left100.take 3
def right101 : List (List ℕ) := left100.drop 3

def left102 : List (List ℕ) := left101.take 2
def right102 : List (List ℕ) := left101.drop 2

def left103 : List (List ℕ) := left102.take 1
def right103 : List (List ℕ) := left102.drop 1

def layer104 : List (List ℕ) := Search.layer prob 7 left103

def left105 : List (List ℕ) := layer104.take 15
def right105 : List (List ℕ) := layer104.drop 15

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject106 : left105.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject107 : right105.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject105 : layer104.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer104 15 reject106 reject107

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject104 : left103.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 left103 (by decide +kernel) reject105

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject108 : right103.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject103 : left102.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left102 1 reject104 reject108

def layer109 : List (List ℕ) := Search.layer prob 7 right102

def left110 : List (List ℕ) := layer109.take 12
def right110 : List (List ℕ) := layer109.drop 12

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject111 : left110.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject112 : right110.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject110 : layer109.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer109 12 reject111 reject112

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject109 : right102.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right102 (by decide +kernel) reject110

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject102 : left101.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left101 2 reject103 reject109

def layer113 : List (List ℕ) := Search.layer prob 7 right101

def left114 : List (List ℕ) := layer113.take 7
def right114 : List (List ℕ) := layer113.drop 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject115 : left114.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject116 : right114.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject114 : layer113.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer113 7 reject115 reject116

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject113 : right101.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right101 (by decide +kernel) reject114

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject101 : left100.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left100 3 reject102 reject113

def layer117 : List (List ℕ) := Search.layer prob 7 right100

def left118 : List (List ℕ) := layer117.take 7
def right118 : List (List ℕ) := layer117.drop 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject119 : left118.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject120 : right118.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject118 : layer117.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer117 7 reject119 reject120

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject117 : right100.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right100 (by decide +kernel) reject118

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject100 : left99.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left99 4 reject101 reject117

def left121 : List (List ℕ) := right99.take 2
def right121 : List (List ℕ) := right99.drop 2

def left122 : List (List ℕ) := left121.take 1
def right122 : List (List ℕ) := left121.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject123 : left122.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def layer124 : List (List ℕ) := Search.layer prob 7 right122

def left125 : List (List ℕ) := layer124.take 15
def right125 : List (List ℕ) := layer124.drop 15

def left126 : List (List ℕ) := left125.take 11
def right126 : List (List ℕ) := left125.drop 11

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject127 : left126.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject128 : right126.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject126 : left125.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) left125 11 reject127 reject128

def left129 : List (List ℕ) := right125.take 5
def right129 : List (List ℕ) := right125.drop 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject130 : left129.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject131 : right129.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject129 : right125.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) right125 5 reject130 reject131

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject125 : layer124.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer124 15 reject126 reject129

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject124 : right122.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right122 (by decide +kernel) reject125

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject122 : left121.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left121 1 reject123 reject124

def left132 : List (List ℕ) := right121.take 1
def right132 : List (List ℕ) := right121.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject133 : left132.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def layer134 : List (List ℕ) := Search.layer prob 7 right132

def left135 : List (List ℕ) := layer134.take 15
def right135 : List (List ℕ) := layer134.drop 15

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject136 : left135.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject137 : right135.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject135 : layer134.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer134 15 reject136 reject137

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject134 : right132.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right132 (by decide +kernel) reject135

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject132 : right121.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right121 1 reject133 reject134

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject121 : right99.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right99 2 reject122 reject132

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject99 : left98.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left98 5 reject100 reject121

def left138 : List (List ℕ) := right98.take 6
def right138 : List (List ℕ) := right98.drop 6

def left139 : List (List ℕ) := left138.take 4
def right139 : List (List ℕ) := left138.drop 4

def left140 : List (List ℕ) := left139.take 1
def right140 : List (List ℕ) := left139.drop 1

def layer141 : List (List ℕ) := Search.layer prob 7 left140

def left142 : List (List ℕ) := layer141.take 7
def right142 : List (List ℕ) := layer141.drop 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject143 : left142.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject144 : right142.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject142 : layer141.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer141 7 reject143 reject144

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject141 : left140.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 left140 (by decide +kernel) reject142

def left145 : List (List ℕ) := right140.take 2
def right145 : List (List ℕ) := right140.drop 2

def left146 : List (List ℕ) := left145.take 1
def right146 : List (List ℕ) := left145.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject147 : left146.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject148 : right146.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject146 : left145.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left145 1 reject147 reject148

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject149 : right145.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject145 : right140.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right140 2 reject146 reject149

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject140 : left139.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left139 1 reject141 reject145

def left150 : List (List ℕ) := right139.take 1
def right150 : List (List ℕ) := right139.drop 1

def layer151 : List (List ℕ) := Search.layer prob 7 left150

def left152 : List (List ℕ) := layer151.take 7
def right152 : List (List ℕ) := layer151.drop 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject153 : left152.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject154 : right152.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject152 : layer151.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer151 7 reject153 reject154

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject151 : left150.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 left150 (by decide +kernel) reject152

def layer155 : List (List ℕ) := Search.layer prob 7 right150

def left156 : List (List ℕ) := layer155.take 8
def right156 : List (List ℕ) := layer155.drop 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject157 : left156.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject158 : right156.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject156 : layer155.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer155 8 reject157 reject158

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject155 : right150.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right150 (by decide +kernel) reject156

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject150 : right139.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right139 1 reject151 reject155

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject139 : left138.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left138 4 reject140 reject150

def left159 : List (List ℕ) := right138.take 3
def right159 : List (List ℕ) := right138.drop 3

def left160 : List (List ℕ) := left159.take 2
def right160 : List (List ℕ) := left159.drop 2

def left161 : List (List ℕ) := left160.take 1
def right161 : List (List ℕ) := left160.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject162 : left161.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def layer163 : List (List ℕ) := Search.layer prob 7 right161

def left164 : List (List ℕ) := layer163.take 8
def right164 : List (List ℕ) := layer163.drop 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject165 : left164.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject166 : right164.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject164 : layer163.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer163 8 reject165 reject166

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject163 : right161.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right161 (by decide +kernel) reject164

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject161 : left160.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left160 1 reject162 reject163

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject167 : right160.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject160 : left159.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left159 2 reject161 reject167

def left168 : List (List ℕ) := right159.take 2
def right168 : List (List ℕ) := right159.drop 2

def left169 : List (List ℕ) := left168.take 1
def right169 : List (List ℕ) := left168.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject170 : left169.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

def layer171 : List (List ℕ) := Search.layer prob 7 right169

def left172 : List (List ℕ) := layer171.take 8
def right172 : List (List ℕ) := layer171.drop 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject173 : left172.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject174 : right172.all (Search.rejected prob 7) = true := by
  apply Search.batch_reject prob 7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject172 : layer171.all (Search.rejected prob 7) = true :=
  allChunks (Search.rejected prob 7) layer171 8 reject173 reject174

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject171 : right169.all (Search.rejected prob 8) = true :=
  Search.split_reject prob 7 right169 (by decide +kernel) reject172

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject169 : left168.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) left168 1 reject170 reject171

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject175 : right168.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject168 : right159.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right159 2 reject169 reject175

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject159 : right138.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right138 3 reject160 reject168

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject138 : right98.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right98 6 reject139 reject159

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject98 : right18.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) right18 9 reject99 reject138

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject18 : layer17.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) layer17 26 reject19 reject98

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject17 : right15.all (Search.rejected prob 9) = true :=
  Search.split_reject prob 8 right15 (by decide +kernel) reject18

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject15 : right13.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right13 1 reject16 reject17

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject13 : right4.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right4 1 reject14 reject15

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject4 : right2.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right2 3 reject5 reject13

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject2 : left1.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) left1 5 reject3 reject4

def left176 : List (List ℕ) := right1.take 13
def right176 : List (List ℕ) := right1.drop 13

def left177 : List (List ℕ) := left176.take 8
def right177 : List (List ℕ) := left176.drop 8

def left178 : List (List ℕ) := left177.take 6
def right178 : List (List ℕ) := left177.drop 6

def left179 : List (List ℕ) := left178.take 3
def right179 : List (List ℕ) := left178.drop 3

def left180 : List (List ℕ) := left179.take 1
def right180 : List (List ℕ) := left179.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject181 : left180.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left182 : List (List ℕ) := right180.take 1
def right182 : List (List ℕ) := right180.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject183 : left182.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject184 : right182.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject182 : right180.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right180 1 reject183 reject184

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject180 : left179.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) left179 1 reject181 reject182

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject185 : right179.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject179 : left178.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) left178 3 reject180 reject185

def left186 : List (List ℕ) := right178.take 1
def right186 : List (List ℕ) := right178.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject187 : left186.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject188 : right186.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject186 : right178.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right178 1 reject187 reject188

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject178 : left177.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) left177 6 reject179 reject186

def left189 : List (List ℕ) := right177.take 2
def right189 : List (List ℕ) := right177.drop 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject190 : left189.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left191 : List (List ℕ) := right189.take 1
def right191 : List (List ℕ) := right189.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject192 : left191.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left193 : List (List ℕ) := right191.take 1
def right193 : List (List ℕ) := right191.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject194 : left193.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def layer195 : List (List ℕ) := Search.layer prob 8 right193

def left196 : List (List ℕ) := layer195.take 23
def right196 : List (List ℕ) := layer195.drop 23

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject197 : left196.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject198 : right196.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject196 : layer195.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) layer195 23 reject197 reject198

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject195 : right193.all (Search.rejected prob 9) = true :=
  Search.split_reject prob 8 right193 (by decide +kernel) reject196

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject193 : right191.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right191 1 reject194 reject195

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject191 : right189.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right189 1 reject192 reject193

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject189 : right177.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right177 2 reject190 reject191

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject177 : left176.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) left176 8 reject178 reject189

def left199 : List (List ℕ) := right176.take 4
def right199 : List (List ℕ) := right176.drop 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject200 : left199.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left201 : List (List ℕ) := right199.take 2
def right201 : List (List ℕ) := right199.drop 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject202 : left201.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left203 : List (List ℕ) := right201.take 1
def right203 : List (List ℕ) := right201.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject204 : left203.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def left205 : List (List ℕ) := right203.take 1
def right205 : List (List ℕ) := right203.drop 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject206 : left205.all (Search.rejected prob 9) = true := by
  apply Search.batch_reject prob 9
  decide +kernel

def layer207 : List (List ℕ) := Search.layer prob 8 right205

def left208 : List (List ℕ) := layer207.take 8
def right208 : List (List ℕ) := layer207.drop 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject209 : left208.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject210 : right208.all (Search.rejected prob 8) = true := by
  apply Search.batch_reject prob 8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject208 : layer207.all (Search.rejected prob 8) = true :=
  allChunks (Search.rejected prob 8) layer207 8 reject209 reject210

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject207 : right205.all (Search.rejected prob 9) = true :=
  Search.split_reject prob 8 right205 (by decide +kernel) reject208

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject205 : right203.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right203 1 reject206 reject207

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject203 : right201.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right201 1 reject204 reject205

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject201 : right199.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right199 2 reject202 reject203

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject199 : right176.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right176 4 reject200 reject201

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject176 : right1.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) right1 13 reject177 reject199

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem reject1 : roots.all (Search.rejected prob 9) = true :=
  allChunks (Search.rejected prob 9) roots 11 reject2 reject176

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (hr : Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 9604162 (5 * i.val + j.val)) C) : 10 ≤ C.size := by
  by_contra! h
  exact refute _ 9 extraRows prob initial
    (by unfold Search.Good; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Search.filter_reject prob 9 initial.sublists reject1) C hf (by omega) hr

def witness : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [18, 15]⟩], 19⟩

end PEqualNP.Outside.V_meta_123592__k10

open PEqualNP.Outside.V_meta_123592__k10 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.V_meta_123592__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604162 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604162 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  constructor
  · refine ⟨witness, ?_, ?_, by decide +kernel, by decide +kernel⟩
    · simp [FanInTwo, witness]
    · unfold NestedCover.ReadsBack
      decide +kernel
  · intro C hf _ hr
    exact lower C hf hr
