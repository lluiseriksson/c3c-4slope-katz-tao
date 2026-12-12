/-!
# Core Ordered Abelian Group and Exact Linear Certificate Engine (`Init`-only)

Defines an abstract ordered abelian group `LinOrdGroup R` (satisfied by `ℝ` for
Shannon entropy in bits or nats, and by `ℤ` for integer polymatroids) together
with exact integer-weighted linear combinations and a kernel-checked certificate
soundness theorem. Uses only Lean 4 `Init` — zero Mathlib, zero `Classical.choice`,
zero `native_decide`, zero `sorry`.
-/

namespace C3cKatzTao

class LinOrdGroup (R : Type) where
  zero : R
  add : R → R → R
  neg : R → R
  le : R → R → Prop
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  add_le_add_left : ∀ {x y} (z : R), le x y → le (add z x) (add z y)

section GroupLemmas
variable {R : Type} [G : LinOrdGroup R]

local infixl:65 " ⊞ " => LinOrdGroup.add
local prefix:75 "⊖" => LinOrdGroup.neg
local notation "𝟘" => LinOrdGroup.zero
local infix:50 " ≼ " => LinOrdGroup.le

theorem g_add_zero (x : R) : x ⊞ 𝟘 = x := by
  rw [LinOrdGroup.add_comm, LinOrdGroup.zero_add]

theorem neg_add_cancel (x : R) : (⊖x) ⊞ x = 𝟘 := by
  rw [LinOrdGroup.add_comm, LinOrdGroup.add_neg_cancel]

theorem add_le_add_right {x y : R} (z : R) (h : x ≼ y) : (x ⊞ z) ≼ (y ⊞ z) := by
  rw [LinOrdGroup.add_comm x z, LinOrdGroup.add_comm y z]
  exact LinOrdGroup.add_le_add_left z h

theorem add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  LinOrdGroup.le_trans (add_le_add_right c h1) (LinOrdGroup.add_le_add_left b h2)

theorem add_nonneg {a b : R} (ha : 𝟘 ≼ a) (hb : 𝟘 ≼ b) : 𝟘 ≼ (a ⊞ b) := by
  have h := add_le_add ha hb
  rw [LinOrdGroup.zero_add] at h
  exact h

theorem neg_zero : (⊖(𝟘 : R)) = 𝟘 := by
  have h := LinOrdGroup.zero_add (⊖(𝟘 : R))
  rw [LinOrdGroup.add_neg_cancel] at h
  exact h.symm

theorem neg_add (x y : R) : ⊖(x ⊞ y) = (⊖x) ⊞ (⊖y) := by
  have h1 : (x ⊞ y) ⊞ ((⊖x) ⊞ (⊖y)) = 𝟘 := by
    calc (x ⊞ y) ⊞ ((⊖x) ⊞ (⊖y))
        = x ⊞ (y ⊞ ((⊖x) ⊞ (⊖y))) := LinOrdGroup.add_assoc _ _ _
      _ = x ⊞ (y ⊞ ((⊖y) ⊞ (⊖x))) := by rw [LinOrdGroup.add_comm (⊖x) (⊖y)]
      _ = x ⊞ ((y ⊞ (⊖y)) ⊞ (⊖x)) := by rw [← LinOrdGroup.add_assoc y (⊖y) (⊖x)]
      _ = x ⊞ (𝟘 ⊞ (⊖x)) := by rw [LinOrdGroup.add_neg_cancel]
      _ = x ⊞ (⊖x) := by rw [LinOrdGroup.zero_add]
      _ = 𝟘 := LinOrdGroup.add_neg_cancel x
  calc ⊖(x ⊞ y)
      = (⊖(x ⊞ y)) ⊞ 𝟘 := (g_add_zero _).symm
    _ = (⊖(x ⊞ y)) ⊞ ((x ⊞ y) ⊞ ((⊖x) ⊞ (⊖y))) := by rw [h1]
    _ = ((⊖(x ⊞ y)) ⊞ (x ⊞ y)) ⊞ ((⊖x) ⊞ (⊖y)) := (LinOrdGroup.add_assoc _ _ _).symm
    _ = 𝟘 ⊞ ((⊖x) ⊞ (⊖y)) := by rw [neg_add_cancel]
    _ = (⊖x) ⊞ (⊖y) := LinOrdGroup.zero_add _

theorem neg_neg (x : R) : ⊖(⊖x) = x := by
  calc ⊖(⊖x)
      = (⊖(⊖x)) ⊞ 𝟘 := (g_add_zero _).symm
    _ = (⊖(⊖x)) ⊞ ((⊖x) ⊞ x) := by rw [neg_add_cancel]
    _ = ((⊖(⊖x)) ⊞ (⊖x)) ⊞ x := (LinOrdGroup.add_assoc _ _ _).symm
    _ = 𝟘 ⊞ x := by rw [neg_add_cancel]
    _ = x := LinOrdGroup.zero_add x

theorem le_iff_sub_nonneg (x y : R) : x ≼ y ↔ 𝟘 ≼ (y ⊞ (⊖x)) := by
  constructor
  · intro h
    have h1 := add_le_add_right (⊖x) h
    rw [LinOrdGroup.add_neg_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right x h
    rw [LinOrdGroup.zero_add, LinOrdGroup.add_assoc, neg_add_cancel, g_add_zero] at h1
    exact h1

def nmul : Nat → R → R
  | 0, _ => 𝟘
  | n + 1, x => x ⊞ nmul n x

theorem nmul_add (m n : Nat) (x : R) : nmul (m + n) x = nmul m x ⊞ nmul n x := by
  induction m with
  | zero => simp [nmul, LinOrdGroup.zero_add]
  | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := Nat.succ_add k n
    rw [h1]
    simp [nmul, ih, LinOrdGroup.add_assoc]

theorem nmul_nonneg (n : Nat) {x : R} (hx : 𝟘 ≼ x) : 𝟘 ≼ nmul n x := by
  induction n with
  | zero => exact LinOrdGroup.le_refl 𝟘
  | succ k ih => exact add_nonneg hx ih

theorem nmul_zero (n : Nat) : nmul n (𝟘 : R) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [nmul, ih, LinOrdGroup.zero_add]

theorem nmul_add_right (n : Nat) (x y : R) : nmul n (x ⊞ y) = nmul n x ⊞ nmul n y := by
  induction n with
  | zero => simp [nmul, LinOrdGroup.zero_add]
  | succ k ih =>
    simp [nmul, ih]
    calc (x ⊞ y) ⊞ (nmul k x ⊞ nmul k y)
        = x ⊞ (y ⊞ (nmul k x ⊞ nmul k y)) := LinOrdGroup.add_assoc _ _ _
      _ = x ⊞ ((nmul k x ⊞ y) ⊞ nmul k y) := by
          rw [← LinOrdGroup.add_assoc y, LinOrdGroup.add_comm y (nmul k x)]
      _ = x ⊞ (nmul k x ⊞ (y ⊞ nmul k y)) := by rw [LinOrdGroup.add_assoc]
      _ = (x ⊞ nmul k x) ⊞ (y ⊞ nmul k y) := (LinOrdGroup.add_assoc _ _ _).symm

theorem nmul_neg (n : Nat) (x : R) : nmul n (⊖x) = ⊖(nmul n x) := by
  induction n with
  | zero => simp [nmul, neg_zero]
  | succ k ih => simp [nmul, ih, neg_add]

theorem nmul_mul (m n : Nat) (x : R) : nmul (m * n) x = nmul m (nmul n x) := by
  induction m with
  | zero => simp [nmul]
  | succ k ih =>
    have h1 : (k + 1) * n = n + k * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [h1, nmul_add, ih]
    rfl

def zmul : Int → R → R
  | Int.ofNat n, x => nmul n x
  | Int.negSucc n, x => ⊖(nmul (n + 1) x)

theorem zmul_zero_left (x : R) : zmul 0 x = 𝟘 := rfl

theorem zmul_one_left (x : R) : zmul 1 x = x := by
  change x ⊞ 𝟘 = x
  exact g_add_zero x

theorem zmul_neg_one_left (x : R) : zmul (-1) x = ⊖x := by
  change ⊖(x ⊞ 𝟘) = ⊖x
  rw [g_add_zero]

theorem zmul_zero_right (c : Int) : zmul c (𝟘 : R) = 𝟘 := by
  cases c with
  | ofNat n => exact nmul_zero n
  | negSucc n => simp [zmul, nmul_zero, neg_zero]

theorem zmul_neg_left (c : Int) (x : R) : zmul (-c) x = ⊖(zmul c x) := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => simp [zmul, nmul, neg_zero]
    | succ k => rfl
  | negSucc n =>
    change nmul (n + 1) x = ⊖(⊖(nmul (n + 1) x))
    exact (neg_neg _).symm

theorem zmul_add_right (c : Int) (x y : R) : zmul c (x ⊞ y) = zmul c x ⊞ zmul c y := by
  cases c with
  | ofNat n => exact nmul_add_right n x y
  | negSucc n => simp [zmul, nmul_add_right, neg_add]

theorem zmul_neg_right (c : Int) (x : R) : zmul c (⊖x) = ⊖(zmul c x) := by
  cases c with
  | ofNat n => exact nmul_neg n x
  | negSucc n => simp [zmul, nmul_neg, neg_neg]

private theorem nmul_sub_aux (a b : Nat) (x : R) :
    nmul a x ⊞ (⊖(nmul b x)) = zmul ((a : Int) - (b : Int)) x := by
  if h : b ≤ a then
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hi : ((b + k : Nat) : Int) - (b : Int) = Int.ofNat k := by
      rw [Int.natCast_add, Int.add_comm (b : Int) (k : Int), Int.add_sub_cancel]
      rfl
    rw [hi, zmul, nmul_add, LinOrdGroup.add_comm (nmul b x), LinOrdGroup.add_assoc,
        LinOrdGroup.add_neg_cancel, g_add_zero]
  else
    have hlt : a < b := Nat.lt_of_not_le h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have h2 : a + 1 + k = a + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    have hi : (a : Int) - ((a + 1 + k : Nat) : Int) = Int.negSucc k := by
      rw [h2, Int.natCast_add, ← Int.sub_sub, Int.sub_self, Int.zero_sub]
      rfl
    rw [hi, zmul, h2, nmul_add, neg_add, ← LinOrdGroup.add_assoc,
        LinOrdGroup.add_neg_cancel, LinOrdGroup.zero_add]

theorem zmul_add_left (a b : Int) (x : R) : zmul (a + b) x = zmul a x ⊞ zmul b x := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact nmul_add m n x
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + (-((n + 1 : Nat) : Int)) = (m : Int) - ((n + 1 : Nat) : Int)
        rw [Int.sub_eq_add_neg]
      rw [h1, ← nmul_sub_aux]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        rw [Int.add_comm, Int.sub_eq_add_neg]
      rw [h1, ← nmul_sub_aux, LinOrdGroup.add_comm]
      rfl
    | negSucc n =>
      have h2 : m + n + 2 = (m + 1) + (n + 1) := by
        rw [Nat.add_assoc m 1 (n + 1), Nat.add_left_comm 1 n 1, ← Nat.add_assoc m n 2]
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change (-((m + 1 : Nat) : Int)) + (-((n + 1 : Nat) : Int)) = -((m + n + 2 : Nat) : Int)
        rw [← Int.neg_add, ← Int.natCast_add, ← h2]
      rw [h1]
      change ⊖(nmul (m + n + 2) x) = (⊖(nmul (m + 1) x)) ⊞ (⊖(nmul (n + 1) x))
      rw [h2, nmul_add, neg_add]

theorem zmul_mul_left (a b : Int) (x : R) : zmul (a * b) x = zmul a (zmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact nmul_mul m n x
    | negSucc n =>
      cases m with
      | zero => simp [zmul, nmul]
      | succ k =>
        have h1 : Int.ofNat (k + 1) * Int.negSucc n = -Int.ofNat ((k + 1) * (n + 1)) := by
          change ((k + 1 : Nat) : Int) * (-((n + 1 : Nat) : Int)) = -(((k + 1) * (n + 1) : Nat) : Int)
          rw [Int.mul_neg, ← Int.natCast_mul]
        rw [h1, zmul_neg_left]
        change ⊖(nmul ((k + 1) * (n + 1)) x) = nmul (k + 1) (⊖(nmul (n + 1) x))
        rw [nmul_neg, nmul_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        change (-((m + 1 : Nat) : Int)) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul, ← Int.natCast_mul]
      rw [h1, zmul_neg_left]
      change ⊖(nmul ((m + 1) * n) x) = ⊖(nmul (m + 1) (nmul n x))
      rw [nmul_mul]
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, ← Int.natCast_mul]
      rw [h1]
      change nmul ((m + 1) * (n + 1)) x = ⊖(nmul (m + 1) (⊖(nmul (n + 1) x)))
      rw [nmul_neg, neg_neg, nmul_mul]

theorem zmul_nonneg {c : Int} (hc : 0 ≤ c) {x : R} (hx : 𝟘 ≼ x) : 𝟘 ≼ zmul c x := by
  cases c with
  | ofNat n => exact nmul_nonneg n hx
  | negSucc n => exact absurd hc (Int.not_le.mpr (Int.negSucc_lt_zero n))

theorem nmul_le_nmul {k : Nat} {x y : R} (h : x ≼ y) : nmul k x ≼ nmul k y := by
  induction k with
  | zero => exact LinOrdGroup.le_refl 𝟘
  | succ m ih => exact add_le_add h ih

def evalSparse (H : Nat → R) : List (Nat × Int) → R
  | [] => 𝟘
  | (i, c) :: rest => zmul c (H i) ⊞ evalSparse H rest

theorem evalSparse_append (H : Nat → R) (xs ys : List (Nat × Int)) :
    evalSparse H (xs ++ ys) = evalSparse H xs ⊞ evalSparse H ys := by
  induction xs with
  | nil => simp [evalSparse, LinOrdGroup.zero_add]
  | cons p tl ih =>
    rcases p with ⟨i, c⟩
    simp [evalSparse, ih, LinOrdGroup.add_assoc]

theorem evalSparse_scale (H : Nat → R) (w : Int) (xs : List (Nat × Int)) :
    evalSparse H (xs.map fun (i, c) => (i, w * c)) = zmul w (evalSparse H xs) := by
  induction xs with
  | nil => simp [evalSparse, zmul_zero_right]
  | cons p tl ih =>
    rcases p with ⟨i, c⟩
    simp [evalSparse, ih, zmul_add_right, zmul_mul_left]

def evalDenseAux (H : Nat → R) (idx : Nat) : List Int → R
  | [] => 𝟘
  | c :: cs => zmul c (H idx) ⊞ evalDenseAux H (idx + 1) cs

def evalDense (H : Nat → R) (cs : List Int) : R := evalDenseAux H 0 cs

theorem evalDenseAux_zero (H : Nat → R) (idx n : Nat) :
    evalDenseAux H idx (List.replicate n 0) = 𝟘 := by
  induction n generalizing idx with
  | zero => rfl
  | succ k ih => simp [List.replicate, evalDenseAux, zmul_zero_left, LinOrdGroup.zero_add, ih]

def addAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | a :: as, 0, c => (a + c) :: as
  | a :: as, k + 1, c => a :: addAt as k c

theorem evalDenseAux_addAt (H : Nat → R) (idx : Nat) (cs : List Int) (pos : Nat) (c : Int)
    (hpos : pos < cs.length) :
    evalDenseAux H idx (addAt cs pos c) = evalDenseAux H idx cs ⊞ zmul c (H (idx + pos)) := by
  induction cs generalizing idx pos with
  | nil => simp at hpos
  | cons a as ih =>
    cases pos with
    | zero =>
      simp [addAt, evalDenseAux, zmul_add_left]
      calc (zmul a (H idx) ⊞ zmul c (H idx)) ⊞ evalDenseAux H (idx + 1) as
          = zmul a (H idx) ⊞ (zmul c (H idx) ⊞ evalDenseAux H (idx + 1) as) :=
              LinOrdGroup.add_assoc _ _ _
        _ = zmul a (H idx) ⊞ (evalDenseAux H (idx + 1) as ⊞ zmul c (H idx)) := by
              rw [LinOrdGroup.add_comm (zmul c (H idx))]
        _ = (zmul a (H idx) ⊞ evalDenseAux H (idx + 1) as) ⊞ zmul c (H idx) :=
              (LinOrdGroup.add_assoc _ _ _).symm
    | succ k =>
      have hk : k < as.length := Nat.lt_of_succ_lt_succ hpos
      simp [addAt, evalDenseAux]
      rw [ih (idx + 1) k hk]
      have hidx : idx + 1 + k = idx + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hidx, LinOrdGroup.add_assoc]

def accumSparse (cs : List Int) : List (Nat × Int) → List Int
  | [] => cs
  | (i, c) :: rest => accumSparse (addAt cs i c) rest

theorem length_addAt (cs : List Int) (pos : Nat) (c : Int) :
    (addAt cs pos c).length = cs.length := by
  induction cs generalizing pos with
  | nil => rfl
  | cons a as ih =>
    cases pos with
    | zero => rfl
    | succ k => simp [addAt, ih]

theorem length_accumSparse (cs : List Int) (xs : List (Nat × Int)) :
    (accumSparse cs xs).length = cs.length := by
  induction xs generalizing cs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨i, c⟩
    simp only [accumSparse]
    rw [ih, length_addAt]

theorem evalDense_accumSparse (H : Nat → R) (cs : List Int) (ts : List (Nat × Int))
    (hb : ∀ p ∈ ts, p.1 < cs.length) :
    evalDense H (accumSparse cs ts) = evalDense H cs ⊞ evalSparse H ts := by
  induction ts generalizing cs with
  | nil => simp [accumSparse, evalSparse, g_add_zero]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    have hi : i < cs.length := hb (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < (addAt cs i c).length := by
      intro q hq
      rw [length_addAt]
      exact hb q (List.mem_cons_of_mem _ hq)
    simp only [accumSparse, evalSparse]
    rw [ih (addAt cs i c) hrest]
    unfold evalDense
    rw [evalDenseAux_addAt H 0 cs i c hi]
    simp only [Nat.zero_add, LinOrdGroup.add_assoc]

def combineRows (n : Nat) (rows : List (Int × List (Nat × Int))) : List Int :=
  rows.foldl (fun acc (w, ts) => accumSparse acc (ts.map fun (i, c) => (i, w * c)))
    (List.replicate n 0)

theorem evalDense_foldl_nonneg (H : Nat → R) (acc : List Int)
    (rows : List (Int × List (Nat × Int)))
    (hacc : 𝟘 ≼ evalDense H acc)
    (hb : ∀ r ∈ rows, ∀ p ∈ r.2, p.1 < acc.length)
    (hvalid : ∀ r ∈ rows, 𝟘 ≼ zmul r.1 (evalSparse H r.2)) :
    𝟘 ≼ evalDense H (rows.foldl (fun a (w, ts) => accumSparse a (ts.map fun (i, c) => (i, w * c))) acc) := by
  induction rows generalizing acc with
  | nil => exact hacc
  | cons r rest ih =>
    rcases r with ⟨w, ts⟩
    simp only [List.foldl_cons]
    have hts_b : ∀ p ∈ ts.map (fun (i, c) => (i, w * c)), p.1 < acc.length := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact hb (w, ts) (List.mem_cons_self ..) q hq
    have hlen : (accumSparse acc (ts.map fun (i, c) => (i, w * c))).length = acc.length :=
      length_accumSparse acc _
    have hnext_nonneg : 𝟘 ≼ evalDense H (accumSparse acc (ts.map fun (i, c) => (i, w * c))) := by
      rw [evalDense_accumSparse H acc _ hts_b, evalSparse_scale]
      exact add_nonneg hacc (hvalid (w, ts) (List.mem_cons_self ..))
    apply ih
    · exact hnext_nonneg
    · intro r' hr' p hp
      rw [hlen]
      exact hb r' (List.mem_cons_of_mem _ hr') p hp
    · intro r' hr'
      exact hvalid r' (List.mem_cons_of_mem _ hr')

theorem cert_sound (H : Nat → R) (n : Nat)
    (rows : List (Int × List (Nat × Int)))
    (target : List Int)
    (hcomb : combineRows n rows = target)
    (hb : ∀ r ∈ rows, ∀ p ∈ r.2, p.1 < n)
    (hvalid : ∀ r ∈ rows, 𝟘 ≼ zmul r.1 (evalSparse H r.2)) :
    𝟘 ≼ evalDense H target := by
  rw [← hcomb]
  unfold combineRows
  apply evalDense_foldl_nonneg
  · unfold evalDense
    rw [evalDenseAux_zero]
    exact LinOrdGroup.le_refl 𝟘
  · intro r hr p hp
    rw [List.length_replicate]
    exact hb r hr p hp
  · exact hvalid

theorem eq_zero_zmul_nonneg {w : Int} {x : R} (hx : x = 𝟘) : 𝟘 ≼ zmul w x := by
  rw [hx, zmul_zero_right]
  exact LinOrdGroup.le_refl 𝟘

theorem evalSparse_quad (H : Nat → R) (i1 i2 i3 i4 : Nat) :
    evalSparse H [(i1, 1), (i2, 1), (i3, -1), (i4, -1)]
    = ((H i1 ⊞ H i2) ⊞ (⊖(H i3))) ⊞ (⊖(H i4)) := by
  simp only [evalSparse, zmul_one_left, zmul_neg_one_left, g_add_zero, LinOrdGroup.add_assoc]

theorem evalSparse_pair (H : Nat → R) (i1 i2 : Nat) :
    evalSparse H [(i1, 1), (i2, -1)] = H i1 ⊞ (⊖(H i2)) := by
  simp only [evalSparse, zmul_one_left, zmul_neg_one_left, g_add_zero]

theorem evalSparse_triple_sub (H : Nat → R) (i1 i2 i3 : Nat) :
    evalSparse H [(i1, 1), (i2, 1), (i3, -1)] = (H i1 ⊞ H i2) ⊞ (⊖(H i3)) := by
  simp only [evalSparse, zmul_one_left, zmul_neg_one_left, g_add_zero, LinOrdGroup.add_assoc]

theorem evalDense_eq_evalSparse (H : Nat → R) (n : Nat) (cs : List Int) (ts : List (Nat × Int))
    (hcs : combineRows n [(1, ts)] = cs)
    (hb : ∀ p ∈ ts, p.1 < n) :
    evalDense H cs = evalSparse H ts := by
  rw [← hcs]
  unfold combineRows
  simp only [List.foldl_cons, List.foldl_nil]
  have hb' : ∀ p ∈ ts.map (fun (i, c) => (i, 1 * c)), p.1 < (List.replicate n (0 : Int)).length := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [List.length_replicate]
    exact hb q hq
  rw [evalDense_accumSparse H _ _ hb', evalSparse_scale, zmul_one_left]
  unfold evalDense
  rw [evalDenseAux_zero, LinOrdGroup.zero_add]

end GroupLemmas
end C3cKatzTao
