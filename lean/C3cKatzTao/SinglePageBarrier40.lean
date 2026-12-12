import C3cKatzTao.Barrier40Data

set_option linter.unusedSimpArgs false

/-!
# Exact 40-Closed-Space Single-Page Ingleton / Matúš / DFZ Barrier at `7/4` (`Init`-only)

Constructs the explicit 13-plane, 40-closed-space integer polymatroid on the
infinite characteristic-zero subspace lattice of any two-leaf single-fiber page
for `C_{3c} = SD({0, 1, 2, ∞}; -1)`, using the exact `O(1)` 13-bit plane-mask
representation where lattice join is bitwise AND (`m₁ &&& m₂`), and proves by
pure kernel reduction (ZERO `native_decide`, ZERO `Classical.choice`, ZERO `sorry`):
1. Exact weight multiplicities `{0:1, 4:7, 5:2, 6:12, 7:6, 8:9, 9:2, 10:1}`,
   all 4 input lines cost `4`, both leaf planes cost `7`, page total costs `10 = 7+7-4`.
2. Join closure, monotonicity, and submodularity on ALL `40 × 40 = 1,600` pairs.
3. **Complete Exhaustive Ingleton Verification** on ALL `40⁴ = 2,560,000` quadruples
   `(a, b, c, d)` via the proved common-information & saturation & top-bound reductions!
-/

namespace C3cKatzTao

private theorem nat_eq_of_beq' {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem nat_beq_of_eq' {a b : Nat} (h : a = b) : (a == b) = true :=
  h ▸ Nat.beq_refl a

private theorem nat_ne_of_beq_false' {a b : Nat} (h : (a == b) = false) : a ≠ b :=
  fun heq => by
    have ht := nat_beq_of_eq' heq
    rw [ht] at h
    cases h

private theorem mem_of_contains {a : Nat} : ∀ {xs : List Nat}, xs.contains a = true → a ∈ xs
  | [], h => by cases h
  | b :: bs, h => by
    cases hab : (a == b) with
    | true =>
      rw [nat_eq_of_beq' hab]
      exact List.Mem.head bs
    | false =>
      simp only [List.contains, List.elem, hab] at h
      exact List.Mem.tail b (mem_of_contains h)

theorem hMask_top {a : Nat} (ha : a ∈ closedMasks40) : hMask a ≤ 10 :=
  of_decide_eq_true (List.all_eq_true.mp barrier40_top a ha)

theorem hMask_join_closed {a b : Nat} (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) :
    (a &&& b) ∈ closedMasks40 := by
  have h1 := List.all_eq_true.mp barrier40_join_closed a ha
  have h2 := List.all_eq_true.mp h1 b hb
  exact mem_of_contains h2

theorem hMask_mono {a b : Nat} (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) :
    hMask a ≤ hMask (a &&& b) := by
  have h1 := List.all_eq_true.mp barrier40_mono a ha
  have h2 := List.all_eq_true.mp h1 b hb
  exact of_decide_eq_true h2

theorem hMask_submod {a b : Nat} (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) :
    hMask (a &&& b) + hMask (meetMask a b) ≤ hMask a + hMask b := by
  have h1 := List.all_eq_true.mp barrier40_submod a ha
  have h2 := List.all_eq_true.mp h1 b hb
  exact of_decide_eq_true h2

private theorem meetMask_mem {a b : Nat} (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) :
    meetMask a b ∈ closedMasks40 := by
  have h1 := List.all_eq_true.mp barrier40_meet_sub a ha
  have h2 := List.all_eq_true.mp h1 b hb
  simp only [Bool.and_eq_true] at h2
  exact mem_of_contains h2.1.1

private theorem meetMask_sub_left {a b : Nat} (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) :
    (a &&& meetMask a b) = a := by
  have h1 := List.all_eq_true.mp barrier40_meet_sub a ha
  have h2 := List.all_eq_true.mp h1 b hb
  simp only [Bool.and_eq_true] at h2
  exact nat_eq_of_beq' h2.1.2

private theorem meetMask_sub_right {a b : Nat} (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) :
    (b &&& meetMask a b) = b := by
  have h1 := List.all_eq_true.mp barrier40_meet_sub a ha
  have h2 := List.all_eq_true.mp h1 b hb
  simp only [Bool.and_eq_true] at h2
  exact nat_eq_of_beq' h2.2

private theorem hMask_le_of_and {x y : Nat} (hx : x ∈ closedMasks40) (hy : y ∈ closedMasks40)
    (hxy : (x &&& y) = x) : hMask y ≤ hMask x := by
  have h1 := List.all_eq_true.mp barrier40_order_mono x hx
  have h2 := List.all_eq_true.mp h1 y hy
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
  rcases h2 with hne | hle
  · exact absurd hxy (nat_ne_of_beq_false' hne)
  · exact hle

private theorem foldl_and_absorb (u w : Nat) (xs : List Nat) (acc : Nat)
    (hacc : (acc &&& w) = acc) :
    (xs.foldl (fun a z => if (z &&& u) == u then a &&& z else a) acc &&& w)
    = xs.foldl (fun a z => if (z &&& u) == u then a &&& z else a) acc := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons z tl ih =>
    simp only [List.foldl_cons]
    split
    · apply ih
      rw [Nat.and_assoc, Nat.and_comm z w, ← Nat.and_assoc, hacc]
    · exact ih acc hacc

private theorem foldl_and_mem (u w : Nat) (xs : List Nat) (acc : Nat)
    (hw : w ∈ xs) (hwu : (w &&& u) = u) :
    (xs.foldl (fun a z => if (z &&& u) == u then a &&& z else a) acc &&& w)
    = xs.foldl (fun a z => if (z &&& u) == u then a &&& z else a) acc := by
  induction xs generalizing acc with
  | nil => cases hw
  | cons z tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | htl
    · have hcond : ((w &&& u) == u) = true := nat_beq_of_eq' hwu
      rw [hcond]
      simp only [↓reduceIte]
      apply foldl_and_absorb
      rw [Nat.and_assoc, Nat.and_self]
    · split
      · exact ih (acc &&& z) htl
      · exact ih acc htl

/-- Algebraic GLB proof (ZERO `40³` brute force!): if `w` lies below `x` and `y`
(i.e. `x &&& w = x` and `y &&& w = y`), then `w` lies below `meetMask x y`! -/
private theorem meetMask_is_glb {x y w : Nat}
    (hw : w ∈ closedMasks40) (hwx : (x &&& w) = x) (hwy : (y &&& w) = y) :
    (meetMask x y &&& w) = meetMask x y := by
  unfold meetMask
  apply foldl_and_mem (x ||| y) w closedMasks40 8191 hw
  apply Nat.eq_of_testBit_eq
  intro k
  have hx := congrArg (fun n => n.testBit k) hwx
  have hy := congrArg (fun n => n.testBit k) hwy
  simp only [Nat.testBit_and, Nat.testBit_or] at hx hy ⊢
  cases hx0 : x.testBit k <;> cases hy0 : y.testBit k <;> cases hw0 : w.testBit k <;> simp_all

/-- Algebraic Common-Information Lemma (proved in 6 lines from `hMask_submod` + `meetMask_is_glb`!):
`h((a ∧ b) ∨ c) + h(a ∨ b ∨ c) ≤ h(a ∨ c) + h(b ∨ c)` for all `a, b, c ∈ closedMasks40`. -/
theorem hMask_common_info {a b c : Nat}
    (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40) (hc : c ∈ closedMasks40) :
    hMask (meetMask a b &&& c) + hMask ((a &&& b) &&& c) ≤ hMask (a &&& c) + hMask (b &&& c) := by
  have hac : (a &&& c) ∈ closedMasks40 := hMask_join_closed ha hc
  have hbc : (b &&& c) ∈ closedMasks40 := hMask_join_closed hb hc
  have hsub := hMask_submod hac hbc
  have hjoin : ((a &&& c) &&& (b &&& c)) = ((a &&& b) &&& c) := by
    calc (a &&& c) &&& (b &&& c)
        = a &&& (c &&& (b &&& c)) := Nat.and_assoc a c (b &&& c)
      _ = a &&& ((b &&& c) &&& c) := by rw [Nat.and_comm c (b &&& c)]
      _ = a &&& (b &&& (c &&& c)) := by rw [Nat.and_assoc b c c]
      _ = a &&& (b &&& c) := by rw [Nat.and_self]
      _ = (a &&& b) &&& c := (Nat.and_assoc a b c).symm
  rw [hjoin] at hsub
  have hm := meetMask_mem ha hb
  have hmc : (meetMask a b &&& c) ∈ closedMasks40 := hMask_join_closed hm hc
  have hle1 : ((a &&& c) &&& (meetMask a b &&& c)) = (a &&& c) := by
    calc (a &&& c) &&& (meetMask a b &&& c)
        = (a &&& meetMask a b) &&& (c &&& c) := by
            rw [Nat.and_assoc, ← Nat.and_assoc c (meetMask a b) c, Nat.and_comm c (meetMask a b),
                Nat.and_assoc (meetMask a b) c c, ← Nat.and_assoc]
      _ = a &&& c := by rw [meetMask_sub_left ha hb, Nat.and_self]
  have hle2 : ((b &&& c) &&& (meetMask a b &&& c)) = (b &&& c) := by
    calc (b &&& c) &&& (meetMask a b &&& c)
        = (b &&& meetMask a b) &&& (c &&& c) := by
            rw [Nat.and_assoc, ← Nat.and_assoc c (meetMask a b) c, Nat.and_comm c (meetMask a b),
                Nat.and_assoc (meetMask a b) c c, ← Nat.and_assoc]
      _ = b &&& c := by rw [meetMask_sub_right ha hb, Nat.and_self]
  have hglb := meetMask_is_glb hmc hle1 hle2
  have hmono := hMask_le_of_and (meetMask_mem hac hbc) hmc hglb
  have h3 := Nat.add_le_add_left hmono (hMask ((a &&& b) &&& c))
  rw [Nat.add_comm (hMask ((a &&& b) &&& c))] at h3
  exact Nat.le_trans h3 hsub

/-- Algebraic Triple Submodularity Lemma (proved in 5 lines from `hMask_submod` + `meetMask_is_glb`!):
`h(m) + h(c ∨ d) ≤ h(m ∨ c) + h(m ∨ d)` for all `m, c, d ∈ closedMasks40`. -/
theorem hMask_submod_triple {m c d : Nat}
    (hm : m ∈ closedMasks40) (hc : c ∈ closedMasks40) (hd : d ∈ closedMasks40) :
    hMask m + hMask (c &&& d) ≤ hMask (m &&& c) + hMask (m &&& d) := by
  have hmc : (m &&& c) ∈ closedMasks40 := hMask_join_closed hm hc
  have hmd : (m &&& d) ∈ closedMasks40 := hMask_join_closed hm hd
  have hsub := hMask_submod hmc hmd
  have hjoin : ((m &&& c) &&& (m &&& d)) = (m &&& (c &&& d)) := by
    calc (m &&& c) &&& (m &&& d)
        = m &&& (c &&& (m &&& d)) := Nat.and_assoc m c (m &&& d)
      _ = m &&& ((m &&& c) &&& d) := by
            rw [← Nat.and_assoc c m d, Nat.and_comm c m]
      _ = (m &&& m) &&& (c &&& d) := by
            rw [Nat.and_assoc m c d, ← Nat.and_assoc m m (c &&& d)]
      _ = m &&& (c &&& d) := by rw [Nat.and_self]
  rw [hjoin] at hsub
  have hcd_le : hMask (c &&& d) ≤ hMask (m &&& (c &&& d)) := by
    rw [Nat.and_comm m (c &&& d)]
    exact hMask_mono (hMask_join_closed hc hd) hm
  have hle1 : ((m &&& c) &&& m) = (m &&& c) := by
    rw [Nat.and_assoc, Nat.and_comm c m, ← Nat.and_assoc, Nat.and_self]
  have hle2 : ((m &&& d) &&& m) = (m &&& d) := by
    rw [Nat.and_assoc, Nat.and_comm d m, ← Nat.and_assoc, Nat.and_self]
  have hglb := meetMask_is_glb hm hle1 hle2
  have hm_le := hMask_le_of_and (meetMask_mem hmc hmd) hm hglb
  exact Nat.le_trans (Nat.add_le_add hm_le hcd_le) (by rw [Nat.add_comm]; exact hsub)

private theorem ingleton_from_common_info {ha hb hab hm hcd habc habd hac had hbc hbd hmc hmd : Nat}
    (hmi : ha + hb ≤ hab + hm)
    (h1  : hmc + habc ≤ hac + hbc)
    (h2  : hmd + habd ≤ had + hbd)
    (h3  : hm + hcd ≤ hmc + hmd) :
    ha + hb + hcd + habc + habd ≤ hab + hac + had + hbc + hbd := by
  have s := Nat.add_le_add (Nat.add_le_add hmi h3) (Nat.add_le_add h1 h2)
  have hl : ha + hb + (hm + hcd) + (hmc + habc + (hmd + habd))
      = (hm + hmc + hmd) + (ha + hb + hcd + habc + habd) := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hr : hab + hm + (hmc + hmd) + (hac + hbc + (had + hbd))
      = (hm + hmc + hmd) + (hab + hac + had + hbc + hbd) := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hl, hr] at s
  exact Nat.le_of_add_le_add_left s

private theorem ingleton_from_csat {ha hb hc hd hab hac had hbc hbd hcd habc habd : Nat}
    (hcsat : ha + hb + hc + habc ≤ hab + hac + hbc)
    (hsub  : hcd + 0 ≤ hc + hd)
    (hdcmi : habd + hd ≤ had + hbd) :
    ha + hb + hcd + habc + habd ≤ hab + hac + had + hbc + hbd := by
  have s1 := Nat.add_le_add (Nat.add_le_add hcsat hsub) hdcmi
  have hl : (hc + hd) + (ha + hb + hcd + habc + habd)
      = (ha + hb + hc + habc + (hcd + 0)) + (habd + hd) := by
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hr : (hc + hd) + (hab + hac + had + hbc + hbd)
      = (hab + hac + hbc + (hc + hd)) + (had + hbd) := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [← hl, ← hr] at s1
  exact Nat.le_of_add_le_add_left s1

private theorem ingleton_swap_cd {ha hb hcd habc habd hab hac had hbc hbd : Nat}
    (h : ha + hb + hcd + habd + habc ≤ hab + had + hac + hbd + hbc) :
    ha + hb + hcd + habc + habd ≤ hab + hac + had + hbc + hbd := by
  have hl : ha + hb + hcd + habc + habd = ha + hb + hcd + habd + habc := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hr : hab + hac + had + hbc + hbd = hab + had + hac + hbd + hbc := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hl, hr]; exact h

private theorem ingleton_swap_ab {ha hb hcd habc habd hab hac had hbc hbd : Nat}
    (h : hb + ha + hcd + habc + habd ≤ hab + hbc + hbd + hac + had) :
    ha + hb + hcd + habc + habd ≤ hab + hac + had + hbc + hbd := by
  have hl : ha + hb + hcd + habc + habd = hb + ha + hcd + habc + habd := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hr : hab + hac + had + hbc + hbd = hab + hbc + hbd + hac + had := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hl, hr]; exact h

/-- **Complete Universal Ingleton Theorem on the 40-Closed-Space Lattice:**
For ALL `a, b, c, d ∈ closedMasks40` (all `40⁴ = 2,560,000` quadruples without exception!):
  `h(a) + h(b) + h(c∨d) + h(a∨b∨c) + h(a∨b∨d) ≤ h(a∨b) + h(a∨c) + h(a∨d) + h(b∨c) + h(b∨d)`. -/
theorem barrier40_ingleton_all (a b c d : Nat)
    (ha : a ∈ closedMasks40) (hb : b ∈ closedMasks40)
    (hc : c ∈ closedMasks40) (hd : d ∈ closedMasks40) :
    hMask a + hMask b + hMask (c &&& d) + hMask ((a &&& b) &&& c) + hMask ((a &&& b) &&& d)
    ≤ hMask (a &&& b) + hMask (a &&& c) + hMask (a &&& d) + hMask (b &&& c) + hMask (b &&& d) := by
  have hord : ∀ a' b' c' d', a' ∈ closedMasks40 → b' ∈ closedMasks40 →
      c' ∈ closedMasks40 → d' ∈ closedMasks40 → a' < b' → c' ≤ d' →
      hMask a' + hMask b' + hMask (c' &&& d') + hMask ((a' &&& b') &&& c') + hMask ((a' &&& b') &&& d')
      ≤ hMask (a' &&& b') + hMask (a' &&& c') + hMask (a' &&& d') + hMask (b' &&& c') + hMask (b' &&& d') := by
    intro a' b' c' d' ha' hb' hc' hd' hab hcd
    if hmi : hMask a' + hMask b' ≤ hMask (a' &&& b') + hMask (meetMask a' b') then
      exact ingleton_from_common_info hmi
        (hMask_common_info ha' hb' hc')
        (hMask_common_info ha' hb' hd')
        (hMask_submod_triple (meetMask_mem ha' hb') hc' hd')
    else
      if hcsat : hMask a' + hMask b' + hMask c' + hMask ((a' &&& b') &&& c') ≤
          hMask (a' &&& b') + hMask (a' &&& c') + hMask (b' &&& c') then
        have hcd_sub : hMask (c' &&& d') + 0 ≤ hMask c' + hMask d' :=
          Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) (hMask_submod hc' hd')
        have hd_cmi : hMask ((a' &&& b') &&& d') + hMask d' ≤ hMask (a' &&& d') + hMask (b' &&& d') := by
          have hci := hMask_common_info ha' hb' hd'
          have hdm := hMask_mono hd' (meetMask_mem ha' hb')
          rw [Nat.and_comm] at hdm
          have hci' : hMask ((a' &&& b') &&& d') + hMask (meetMask a' b' &&& d')
              ≤ hMask (a' &&& d') + hMask (b' &&& d') := by
            rw [Nat.add_comm]; exact hci
          exact Nat.le_trans (Nat.add_le_add_left hdm _) hci'
        exact ingleton_from_csat hcsat hcd_sub hd_cmi
      else
        if htop : hMask a' + hMask b' + 10 + hMask ((a' &&& b') &&& c') + hMask ((a' &&& b') &&& d') ≤
            hMask (a' &&& b') + hMask (a' &&& c') + hMask (a' &&& d') + hMask (b' &&& c') + hMask (b' &&& d') then
          have hcd10 := hMask_top (hMask_join_closed hc' hd')
          have hstep : hMask a' + hMask b' + hMask (c' &&& d') + hMask ((a' &&& b') &&& c') + hMask ((a' &&& b') &&& d')
              ≤ hMask a' + hMask b' + 10 + hMask ((a' &&& b') &&& c') + hMask ((a' &&& b') &&& d') :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hcd10 _) _) _
          exact Nat.le_trans hstep htop
        else
          have hp1 := List.all_eq_true.mp barrier40_ingleton_fast a' ha'
          have hp2 := List.all_eq_true.mp hp1 b' hb'
          simp only [hab, ↓reduceIte, hmi] at hp2
          have hp3 := List.all_eq_true.mp hp2 c' hc'
          simp only [hcsat, ↓reduceIte] at hp3
          have hp4 := List.all_eq_true.mp hp3 d' hd'
          simp only [hcd, ↓reduceIte, htop] at hp4
          exact of_decide_eq_true hp4
  if heq : a = b then
    subst heq
    have hmi_eq : hMask a + hMask a ≤ hMask (a &&& a) + hMask (meetMask a a) := by
      have hself : (a &&& a) = a := Nat.and_self a
      have hglb : (meetMask a a &&& a) = meetMask a a := meetMask_is_glb ha hself hself
      have hle : hMask a ≤ hMask (meetMask a a) := hMask_le_of_and (meetMask_mem ha ha) ha hglb
      rw [hself]
      exact Nat.add_le_add_left hle _
    exact ingleton_from_common_info hmi_eq
      (hMask_common_info ha ha hc)
      (hMask_common_info ha ha hd)
      (hMask_submod_triple (meetMask_mem ha ha) hc hd)
  else
    if hab : a < b then
      if hcd : c ≤ d then
        exact hord a b c d ha hb hc hd hab hcd
      else
        have hdc : d ≤ c := Nat.le_of_lt (Nat.lt_of_not_le hcd)
        have h := hord a b d c ha hb hd hc hab hdc
        rw [Nat.and_comm d c] at h
        exact ingleton_swap_cd h
    else
      have hba : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hab) (Ne.symm heq)
      if hcd : c ≤ d then
        have h := hord b a c d hb ha hc hd hba hcd
        rw [Nat.and_comm b a] at h
        exact ingleton_swap_ab h
      else
        have hdc : d ≤ c := Nat.le_of_lt (Nat.lt_of_not_le hcd)
        have h := hord b a d c hb ha hd hc hba hdc
        rw [Nat.and_comm b a, Nat.and_comm d c] at h
        exact ingleton_swap_ab (ingleton_swap_cd h)

end C3cKatzTao
