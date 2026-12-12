import C3cKatzTao.Core

/-!
# Four-Slope Exact All-Abelian-Group `7/4` Inequality & 3-Slope Ingleton Drop (`Init`-only)

Formalizes:
1. The exact all-abelian-group 4-slope inequality (pure-Shannon certificate):
     `3 H(X, Y) + H(X - Y) ≤ 2 H(X) + 2 H(Y) + 2 H(X + Y) + H(X + 2Y)`
   and hence `4 H(X - Y) ≤ 7 M` (`C_{3c} ≤ 7/4`).
2. The 4-line 3-slope `S`-star Ingleton drop:
     `5 H(X - Y) ≤ 9 M` (`9/5 < 11/6`),
   contrasting sharply with the 4-slope two-page Ingleton barrier at `7/4`.
-/

namespace C3cKatzTao
section FourSlope
variable {R : Type} [LinOrdGroup R]

local infixl:65 " ⊞ " => LinOrdGroup.add
local prefix:75 "⊖" => LinOrdGroup.neg
local notation "𝟘" => LinOrdGroup.zero
local infix:50 " ≼ " => LinOrdGroup.le

structure FourSlopeModel (R : Type) [LinOrdGroup R] where
  H : Nat → R
  sub_y_t     : 𝟘 ≼ (H 1 ⊞ H 6) ⊞ (⊖(H 12))
  sub_s_u     : 𝟘 ≼ (H 3 ⊞ H 4) ⊞ (⊖(H 13))
  sub_ytk_suk : 𝟘 ≼ ((H 14 ⊞ H 15) ⊞ (⊖(H 8))) ⊞ (⊖(H 16))
  sub_k_z     : 𝟘 ≼ (H 8 ⊞ H 2) ⊞ (⊖(H 17))
  sub_kzd_dx  : 𝟘 ≼ ((H 18 ⊞ H 19) ⊞ (⊖(H 7))) ⊞ (⊖(H 20))
  mono_d_xyd  : H 7 ≼ H 21
  ci_xy_wz    : ((H 9 ⊞ H 10) ⊞ (⊖(H 0))) ⊞ (⊖(H 11)) = 𝟘
  swap_y_z    : H 1 = H 2
  swap_s_u    : H 3 = H 4
  swap_a_t    : H 5 = H 6
  swap_wz_xy  : H 10 = H 9
  fd_yt_ytk   : H 12 = H 14
  fd_su_suk   : H 13 = H 15
  fd_ytsuk    : H 16 = H 11
  fd_kz_kzd   : H 17 = H 18
  fd_xy_dx    : H 9 = H 19
  fd_kzdx     : H 20 = H 11
  fd_xy_xyd   : H 9 = H 21

-- The 16 telescoping rows yielding 3*H(xy) + H(d) ≤ 2*H(x) + 2*H(y) + 2*H(s) + H(a):
def fourSlopeRows : List (Int × List (Nat × Int)) := [
  (1,  [(1, 1), (6, 1), (12, -1)]),
  (1,  [(3, 1), (4, 1), (13, -1)]),
  (1,  [(14, 1), (15, 1), (8, -1), (16, -1)]),
  (1,  [(8, 1), (2, 1), (17, -1)]),
  (1,  [(18, 1), (19, 1), (7, -1), (20, -1)]),
  (-2, [(9, 1), (10, 1), (0, -1), (11, -1)]),
  (1,  [(1, 1), (2, -1)]),
  (1,  [(3, 1), (4, -1)]),
  (1,  [(5, 1), (6, -1)]),
  (2,  [(10, 1), (9, -1)]),
  (1,  [(12, 1), (14, -1)]),
  (1,  [(13, 1), (15, -1)]),
  (1,  [(16, 1), (11, -1)]),
  (1,  [(17, 1), (18, -1)]),
  (1,  [(9, 1), (19, -1)]),
  (1,  [(20, 1), (11, -1)])
]

def fourSlopeStrongTarget : List Int :=
  [2, 2, 0, 2, 0, 1, 0, -1, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def fourSlopeStrongSparse : List (Nat × Int) :=
  [(0, 2), (1, 2), (3, 2), (5, 1), (9, -3), (7, -1)]

theorem fourSlope_combine_ok : combineRows 22 fourSlopeRows = fourSlopeStrongTarget := by decide

theorem four_slope_strong_all_abelian (M : FourSlopeModel R) :
    𝟘 ≼ evalDense M.H fourSlopeStrongTarget := by
  apply cert_sound M.H 22 fourSlopeRows fourSlopeStrongTarget fourSlope_combine_ok
  · decide
  · intro r hr
    simp only [fourSlopeRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact M.sub_y_t)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact M.sub_s_u)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_quad]; exact M.sub_ytk_suk)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact M.sub_k_z)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_quad]; exact M.sub_kzd_dx)
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_quad]; exact M.ci_xy_wz)
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.swap_y_z, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.swap_s_u, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.swap_a_t, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.swap_wz_xy, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.fd_yt_ytk, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.fd_su_suk, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.fd_ytsuk, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.fd_kz_kzd, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.fd_xy_dx, LinOrdGroup.add_neg_cancel])
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_pair, M.fd_kzdx, LinOrdGroup.add_neg_cancel])

theorem four_slope_7_4 (M : FourSlopeModel R) (B : R)
    (hx : M.H 0 ≼ B) (hy : M.H 1 ≼ B) (hs : M.H 3 ≼ B) (ha : M.H 5 ≼ B) :
    nmul 4 (M.H 7) ≼ nmul 7 B := by
  have h1 := four_slope_strong_all_abelian M
  rw [evalDense_eq_evalSparse M.H 22 fourSlopeStrongTarget fourSlopeStrongSparse (by decide) (by decide)] at h1
  have hle : nmul 3 (M.H 9) ⊞ M.H 7 ≼
      ((nmul 2 (M.H 0) ⊞ nmul 2 (M.H 1)) ⊞ nmul 2 (M.H 3)) ⊞ M.H 5 := by
    apply (le_iff_sub_nonneg _ _).mpr
    simp only [fourSlopeStrongSparse, evalSparse, zmul_one_left, zmul_neg_one_left, g_add_zero] at h1
    have heq : (((nmul 2 (M.H 0) ⊞ nmul 2 (M.H 1)) ⊞ nmul 2 (M.H 3)) ⊞ M.H 5) ⊞ ⊖(nmul 3 (M.H 9) ⊞ M.H 7)
      = zmul 2 (M.H 0) ⊞ (zmul 2 (M.H 1) ⊞ (zmul 2 (M.H 3) ⊞ (M.H 5 ⊞ (zmul (-3) (M.H 9) ⊞ ⊖M.H 7)))) := by
      rw [neg_add]
      simp only [LinOrdGroup.add_assoc]
      rfl
    rw [heq]
    exact h1
  have hd_xy : M.H 7 ≼ M.H 9 := by
    rw [M.fd_xy_xyd]
    exact M.mono_d_xyd
  have h4d : nmul 4 (M.H 7) ≼ nmul 3 (M.H 9) ⊞ M.H 7 := by
    have h3 : nmul 3 (M.H 7) ≼ nmul 3 (M.H 9) := nmul_le_nmul hd_xy
    have h4 : nmul 3 (M.H 7) ⊞ M.H 7 ≼ nmul 3 (M.H 9) ⊞ M.H 7 := add_le_add_right _ h3
    have h31 : nmul 4 (M.H 7) = nmul 3 (M.H 7) ⊞ M.H 7 := by
      have : (4 : Nat) = 3 + 1 := rfl
      rw [this, nmul_add]
      change nmul 3 (M.H 7) ⊞ (M.H 7 ⊞ 𝟘) = nmul 3 (M.H 7) ⊞ M.H 7
      rw [g_add_zero]
    rw [h31]
    exact h4
  have hrhs : ((nmul 2 (M.H 0) ⊞ nmul 2 (M.H 1)) ⊞ nmul 2 (M.H 3)) ⊞ M.H 5 ≼ nmul 7 B := by
    have a1 := add_le_add (nmul_le_nmul (k := 2) hx) (nmul_le_nmul (k := 2) hy)
    have a2 := add_le_add a1 (nmul_le_nmul (k := 2) hs)
    have a3 := add_le_add a2 ha
    rw [← nmul_add, ← nmul_add] at a3
    have h61 : nmul 6 B ⊞ B = nmul 7 B := by
      have : (7 : Nat) = 6 + 1 := rfl
      rw [this, nmul_add]
      change nmul 6 B ⊞ B = nmul 6 B ⊞ (B ⊞ 𝟘)
      rw [g_add_zero]
    rw [h61] at a3
    exact a3
  exact LinOrdGroup.le_trans (LinOrdGroup.le_trans h4d hle) hrhs

structure ThreeSlopeIngletonModel (R : Type) [LinOrdGroup R] where
  H : Nat → R
  ing : 𝟘 ≼ evalSparse H
    [(0, -1), (1, -1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, -1), (10, -1), (11, -1)]
  ci_W   : ((H 3 ⊞ H 3) ⊞ (⊖(H 2))) ⊞ (⊖(H 4)) = 𝟘
  eq_Ku  : H 4 ≼ H 9
  eq_abK : H 4 ≼ H 10
  eq_abu : H 4 ≼ H 11
  ub_aK  : H 5 ≼ H 0 ⊞ H 1
  ub_bK  : H 6 ≼ H 1 ⊞ H 0
  ub_au  : H 7 ≼ H 0 ⊞ H 0
  ub_bu  : H 8 ≼ H 1 ⊞ H 1

def threeSlopeIngRows : List (Int × List (Nat × Int)) := [
  (1,  [(0, -1), (1, -1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, -1), (10, -1), (11, -1)]),
  (1,  [(0, 1), (1, 1), (5, -1)]),
  (1,  [(1, 1), (0, 1), (6, -1)]),
  (1,  [(0, 1), (0, 1), (7, -1)]),
  (1,  [(1, 1), (1, 1), (8, -1)]),
  (1,  [(9, 1), (4, -1)]),
  (1,  [(10, 1), (4, -1)]),
  (1,  [(11, 1), (4, -1)]),
  (-3, [(3, 1), (3, 1), (2, -1), (4, -1)])
]

def threeSlopeIngTarget : List Int := [3, 3, 3, -5, 0, 0, 0, 0, 0, 0, 0, 0]

theorem threeSlopeIng_combine_ok : combineRows 12 threeSlopeIngRows = threeSlopeIngTarget := by decide

theorem three_slope_ingleton_9_5 (T : ThreeSlopeIngletonModel R) :
    𝟘 ≼ evalDense T.H threeSlopeIngTarget := by
  apply cert_sound T.H 12 threeSlopeIngRows threeSlopeIngTarget threeSlopeIng_combine_ok
  · decide
  · intro r hr
    simp only [threeSlopeIngRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmul_nonneg (by decide) T.ing
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact (le_iff_sub_nonneg _ _).mp T.ub_aK)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact (le_iff_sub_nonneg _ _).mp T.ub_bK)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact (le_iff_sub_nonneg _ _).mp T.ub_au)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_triple_sub]; exact (le_iff_sub_nonneg _ _).mp T.ub_bu)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_pair]; exact (le_iff_sub_nonneg _ _).mp T.eq_Ku)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_pair]; exact (le_iff_sub_nonneg _ _).mp T.eq_abK)
    · exact zmul_nonneg (by decide) (by rw [evalSparse_pair]; exact (le_iff_sub_nonneg _ _).mp T.eq_abu)
    · exact eq_zero_zmul_nonneg (by rw [evalSparse_quad]; exact T.ci_W)

end FourSlope
end C3cKatzTao
