import C3cKatzTao.Core

/-!
# Universal Matúš (`s ≥ 1`) and 10-DFZ Implication from Ingleton (`Init`-only)

Proves algebraically in any `LinOrdGroup R` that:
1. For EVERY natural number `s : Nat`, the Matúš non-Shannon inequality `I_s` is a
   non-negative integer linear combination of Ingleton `J(A,B;C,F)` and conditional
   mutual informations `I(A;B|C)`, `I(A;C|B)`, `I(B;C|A)`.
2. All ten Dougherty–Freiling–Zeger (DFZ 2011) non-Shannon inequalities
   `{5, 7, 8, 33, 35, 56, 60, 77, 107, 109}` are exact non-negative integer
   combinations of `J` and `{I(A;B|C), I(A;C|B), I(B;C|A), I(C;F|A)}`.
-/

set_option linter.unusedSimpArgs false

namespace C3cKatzTao
section NonShannon
variable {R : Type} [LinOrdGroup R]

local notation "𝟘" => LinOrdGroup.zero
local infix:50 " ≼ " => LinOrdGroup.le

def ingletonRow : List (Nat × Int) :=
  [(1, -1), (2, -1), (3, 1), (5, 1), (6, 1), (9, 1), (10, 1), (7, -1), (11, -1), (12, -1)]

def cmi_ab_c : List (Nat × Int) := [(5, 1), (6, 1), (4, -1), (7, -1)]
def cmi_ac_b : List (Nat × Int) := [(3, 1), (6, 1), (2, -1), (7, -1)]
def cmi_bc_a : List (Nat × Int) := [(3, 1), (5, 1), (1, -1), (7, -1)]
def cmi_cd_a : List (Nat × Int) := [(5, 1), (9, 1), (1, -1), (13, -1)]

private theorem row_lt_16_ing : ∀ p ∈ ingletonRow, p.1 < 16 := by decide
private theorem row_lt_16_1 : ∀ p ∈ cmi_ab_c, p.1 < 16 := by decide
private theorem row_lt_16_2 : ∀ p ∈ cmi_ac_b, p.1 < 16 := by decide
private theorem row_lt_16_3 : ∀ p ∈ cmi_bc_a, p.1 < 16 := by decide
private theorem row_lt_16_4 : ∀ p ∈ cmi_cd_a, p.1 < 16 := by decide

theorem nonneg_from_ingleton_cmi (H : Nat → R)
    (hJ  : 𝟘 ≼ evalSparse H ingletonRow)
    (h1  : 𝟘 ≼ evalSparse H cmi_ab_c)
    (h2  : 𝟘 ≼ evalSparse H cmi_ac_b)
    (h3  : 𝟘 ≼ evalSparse H cmi_bc_a)
    (h4  : 𝟘 ≼ evalSparse H cmi_cd_a)
    (wJ w1 w2 w3 w4 : Int)
    (hwJ : 0 ≤ wJ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (target : List Int)
    (hcomb : combineRows 16
      [(wJ, ingletonRow), (w1, cmi_ab_c), (w2, cmi_ac_b), (w3, cmi_bc_a), (w4, cmi_cd_a)]
      = target) :
    𝟘 ≼ evalDense H target := by
  apply cert_sound H 16
    [(wJ, ingletonRow), (w1, cmi_ab_c), (w2, cmi_ac_b), (w3, cmi_bc_a), (w4, cmi_cd_a)]
    target hcomb
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact row_lt_16_ing
    · exact row_lt_16_1
    · exact row_lt_16_2
    · exact row_lt_16_3
    · exact row_lt_16_4
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact zmul_nonneg hwJ hJ
    · exact zmul_nonneg hw1 h1
    · exact zmul_nonneg hw2 h2
    · exact zmul_nonneg hw3 h3
    · exact zmul_nonneg hw4 h4

def matusTarget (s : Nat) : List Int :=
  let si : Int := (s : Int)
  let t : Int := ((s * (s + 1) / 2 : Nat) : Int)
  [ 0,
    -(si + 1),
    -(si + t),
    si + t + 1,
    -t,
    si + t + 1,
    si + 2 * t,
    -(si + 2 * t + 1),
    0,
    si,
    si,
    -si,
    -si,
    0,
    0,
    0
  ]

theorem matus_universal_from_ingleton (H : Nat → R) (s : Nat)
    (hJ  : 𝟘 ≼ evalSparse H ingletonRow)
    (h1  : 𝟘 ≼ evalSparse H cmi_ab_c)
    (h2  : 𝟘 ≼ evalSparse H cmi_ac_b)
    (h3  : 𝟘 ≼ evalSparse H cmi_bc_a)
    (h4  : 𝟘 ≼ evalSparse H cmi_cd_a) :
    𝟘 ≼ evalDense H (matusTarget s) := by
  apply nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 (s : Int) ((s * (s + 1) / 2 : Nat) : Int)
    ((s * (s + 1) / 2 : Nat) : Int) 1 0
  · exact Int.natCast_nonneg s
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · decide
  · decide
  · simp only [combineRows, List.foldl, List.map, accumSparse, addAt, List.replicate,
      ingletonRow, cmi_ab_c, cmi_ac_b, cmi_bc_a, cmi_cd_a, matusTarget,
      Int.mul_one, Int.mul_neg, Int.zero_mul, Int.zero_add, Int.add_zero]
    simp only [List.cons.injEq, and_true, true_and]
    repeat' apply And.intro
    all_goals
      first
      | rfl
      | simp only [Int.neg_add, Int.two_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]

def dfz5Target   : List Int := [0, -4, -5, 7, -1, 5, 6, -8, 0, 2, 2, -2, -2, 0, 0, 0]
def dfz7Target   : List Int := [0, -3, -4, 5, -3, 6, 7, -8, 0, 2, 2, -2, -2, 0, 0, 0]
def dfz8Target   : List Int := [0, -3, -5, 6, -2, 5, 7, -8, 0, 2, 2, -2, -2, 0, 0, 0]
def dfz33Target  : List Int := [0, -9, -7, 9, -2, 11, 9, -11, 0, 7, 3, -3, -3, -4, 0, 0]
def dfz35Target  : List Int := [0, -19, -16, 18, -9, 28, 25, -27, 0, 17, 6, -6, -6, -11, 0, 0]
def dfz56Target  : List Int := [0, -5, -5, 7, -6, 11, 11, -13, 0, 3, 3, -3, -3, 0, 0, 0]
def dfz60Target  : List Int := [0, -5, -9, 11, -2, 7, 11, -13, 0, 3, 3, -3, -3, 0, 0, 0]
def dfz77Target  : List Int := [0, -5, -13, 14, -10, 15, 23, -24, 0, 4, 4, -4, -4, 0, 0, 0]
def dfz107Target : List Int := [0, -12, -13, 14, -9, 21, 22, -23, 0, 11, 4, -4, -4, -7, 0, 0]
def dfz109Target : List Int := [0, -4, -8, 9, -5, 9, 13, -14, 0, 3, 3, -3, -3, 0, 0, 0]

theorem dfz5_from_ingleton   (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz5Target   := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 2 1 3 2 0  (by decide) (by decide) (by decide) (by decide) (by decide) dfz5Target   rfl
theorem dfz7_from_ingleton   (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz7Target   := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 2 3 2 1 0  (by decide) (by decide) (by decide) (by decide) (by decide) dfz7Target   rfl
theorem dfz8_from_ingleton   (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz8Target   := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 2 2 3 1 0  (by decide) (by decide) (by decide) (by decide) (by decide) dfz8Target   rfl
theorem dfz33_from_ingleton  (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz33Target  := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 3 2 4 2 4  (by decide) (by decide) (by decide) (by decide) (by decide) dfz33Target  rfl
theorem dfz35_from_ingleton  (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz35Target  := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 6 9 10 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) dfz35Target  rfl
theorem dfz56_from_ingleton  (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz56Target  := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 3 6 2 2 0  (by decide) (by decide) (by decide) (by decide) (by decide) dfz56Target  rfl
theorem dfz60_from_ingleton  (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz60Target  := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 3 2 6 2 0  (by decide) (by decide) (by decide) (by decide) (by decide) dfz60Target  rfl
theorem dfz77_from_ingleton  (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz77Target  := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 4 10 9 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) dfz77Target  rfl
theorem dfz107_from_ingleton (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz107Target := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 4 9 9 1 7  (by decide) (by decide) (by decide) (by decide) (by decide) dfz107Target rfl
theorem dfz109_from_ingleton (H : Nat → R) (hJ : 𝟘 ≼ evalSparse H ingletonRow) (h1 : 𝟘 ≼ evalSparse H cmi_ab_c) (h2 : 𝟘 ≼ evalSparse H cmi_ac_b) (h3 : 𝟘 ≼ evalSparse H cmi_bc_a) (h4 : 𝟘 ≼ evalSparse H cmi_cd_a) : 𝟘 ≼ evalDense H dfz109Target := nonneg_from_ingleton_cmi H hJ h1 h2 h3 h4 3 5 5 1 0  (by decide) (by decide) (by decide) (by decide) (by decide) dfz109Target rfl

end NonShannon
end C3cKatzTao
