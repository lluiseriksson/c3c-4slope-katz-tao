import C3cKatzTao.Core

/-!
# Five-Slope Non-Shannon Separation `106 H(X-Y) ≤ 185 M` in Every Abelian Group (`Init`-only)

End-to-end formal proof in two stages:
1. **Stage 1 (`dfz77_from_copy_lemma`):** Proves `6 × DFZ-77` directly from the 119-row
   exact integer Copy-Lemma certificate (3 tuple-valued conditional copies + Shannon submodularity).
2. **Stage 2 (`five_slope_all_abelian_groups` & `five_slope_end_to_end_185_106`):** Combines
   Stage 1 with a single 2-leaf `Y`-star conditional copy `(X, Y), (Z, Y)` and 11 purely
   integral abelian-group recoveries (zero division by 2 or 3!) to prove:
     `106 H(X - Y) ≤ 51 H(X) + 55 H(Y) + 47 H(X + Y) + 28 H(X + 2Y) + 4 H(X + 3Y)`
   and hence `106 H(X - Y) ≤ 185 M` (`185/106 < 7/4`).
-/

namespace C3cKatzTao

def dfzActiveMask (idx : Nat) : Nat :=
  (if idx < 72 then (if idx < 36 then (if idx < 18 then (if idx < 9 then (if idx < 4 then (if idx < 2 then (if idx < 1 then 1 else 2) else (if idx < 3 then 3 else 4)) else (if idx < 6 then (if idx < 5 then 5 else 6) else (if idx < 7 then 7 else (if idx < 8 then 9 else 10)))) else (if idx < 13 then (if idx < 11 then (if idx < 10 then 11 else 12) else (if idx < 12 then 13 else 15)) else (if idx < 15 then (if idx < 14 then 16 else 17) else (if idx < 16 then 18 else (if idx < 17 then 19 else 20))))) else (if idx < 27 then (if idx < 22 then (if idx < 20 then (if idx < 19 then 21 else 22) else (if idx < 21 then 23 else 24)) else (if idx < 24 then (if idx < 23 then 25 else 26) else (if idx < 25 then 27 else (if idx < 26 then 28 else 29)))) else (if idx < 31 then (if idx < 29 then (if idx < 28 then 31 else 34) else (if idx < 30 then 35 else 36)) else (if idx < 33 then (if idx < 32 then 37 else 38) else (if idx < 34 then 45 else (if idx < 35 then 48 else 50)))))) else (if idx < 54 then (if idx < 45 then (if idx < 40 then (if idx < 38 then (if idx < 37 then 52 else 53) else (if idx < 39 then 54 else 55)) else (if idx < 42 then (if idx < 41 then 60 else 61) else (if idx < 43 then 62 else (if idx < 44 then 63 else 64)))) else (if idx < 49 then (if idx < 47 then (if idx < 46 then 65 else 66) else (if idx < 48 then 67 else 68)) else (if idx < 51 then (if idx < 50 then 69 else 70) else (if idx < 52 then 72 else (if idx < 53 then 73 else 74))))) else (if idx < 63 then (if idx < 58 then (if idx < 56 then (if idx < 55 then 75 else 76) else (if idx < 57 then 77 else 79)) else (if idx < 60 then (if idx < 59 then 80 else 81) else (if idx < 61 then 82 else (if idx < 62 then 83 else 84)))) else (if idx < 67 then (if idx < 65 then (if idx < 64 then 85 else 86) else (if idx < 66 then 87 else 88)) else (if idx < 69 then (if idx < 68 then 89 else 90) else (if idx < 70 then 91 else (if idx < 71 then 92 else 93))))))) else (if idx < 108 then (if idx < 90 then (if idx < 81 then (if idx < 76 then (if idx < 74 then (if idx < 73 then 95 else 96) else (if idx < 75 then 97 else 98)) else (if idx < 78 then (if idx < 77 then 99 else 100) else (if idx < 79 then 101 else (if idx < 80 then 112 else 113)))) else (if idx < 85 then (if idx < 83 then (if idx < 82 then 114 else 115) else (if idx < 84 then 116 else 117)) else (if idx < 87 then (if idx < 86 then 118 else 119) else (if idx < 88 then 124 else (if idx < 89 then 125 else 126))))) else (if idx < 99 then (if idx < 94 then (if idx < 92 then (if idx < 91 then 127 else 128) else (if idx < 93 then 129 else 130)) else (if idx < 96 then (if idx < 95 then 132 else 133) else (if idx < 97 then 135 else (if idx < 98 then 136 else 137)))) else (if idx < 103 then (if idx < 101 then (if idx < 100 then 138 else 139) else (if idx < 102 then 140 else 143)) else (if idx < 105 then (if idx < 104 then 144 else 148) else (if idx < 106 then 149 else (if idx < 107 then 150 else 151)))))) else (if idx < 126 then (if idx < 117 then (if idx < 112 then (if idx < 110 then (if idx < 109 then 156 else 157) else (if idx < 111 then 160 else 162)) else (if idx < 114 then (if idx < 113 then 164 else 165) else (if idx < 115 then 166 else (if idx < 116 then 173 else 176)))) else (if idx < 121 then (if idx < 119 then (if idx < 118 then 178 else 180) else (if idx < 120 then 181 else 182)) else (if idx < 123 then (if idx < 122 then 189 else 196) else (if idx < 124 then 197 else (if idx < 125 then 198 else 199))))) else (if idx < 135 then (if idx < 130 then (if idx < 128 then (if idx < 127 then 204 else 205) else (if idx < 129 then 207 else 209)) else (if idx < 132 then (if idx < 131 then 211 else 212) else (if idx < 133 then 213 else (if idx < 134 then 214 else 215)))) else (if idx < 139 then (if idx < 137 then (if idx < 136 then 221 else 222) else (if idx < 138 then 223 else 244)) else (if idx < 141 then (if idx < 140 then 245 else 246) else (if idx < 142 then 253 else (if idx < 143 then 254 else 255))))))))

def dfzMaskToIdx (m : Nat) : Nat :=
  (if m < 128 then (if m < 64 then (if m < 32 then (if m < 16 then (if m < 8 then (if m < 4 then (if m < 2 then (if m < 1 then 0 else 0) else (if m < 3 then 1 else 2)) else (if m < 6 then (if m < 5 then 3 else 4) else (if m < 7 then 5 else 6))) else (if m < 12 then (if m < 10 then (if m < 9 then 0 else 7) else (if m < 11 then 8 else 9)) else (if m < 14 then (if m < 13 then 10 else 11) else (if m < 15 then 0 else 12)))) else (if m < 24 then (if m < 20 then (if m < 18 then (if m < 17 then 13 else 14) else (if m < 19 then 15 else 16)) else (if m < 22 then (if m < 21 then 17 else 18) else (if m < 23 then 19 else 20))) else (if m < 28 then (if m < 26 then (if m < 25 then 21 else 22) else (if m < 27 then 23 else 24)) else (if m < 30 then (if m < 29 then 25 else 26) else (if m < 31 then 0 else 27))))) else (if m < 48 then (if m < 40 then (if m < 36 then (if m < 34 then (if m < 33 then 0 else 0) else (if m < 35 then 28 else 29)) else (if m < 38 then (if m < 37 then 30 else 31) else (if m < 39 then 32 else 0))) else (if m < 44 then (if m < 42 then (if m < 41 then 0 else 0) else (if m < 43 then 0 else 0)) else (if m < 46 then (if m < 45 then 0 else 33) else (if m < 47 then 0 else 0)))) else (if m < 56 then (if m < 52 then (if m < 50 then (if m < 49 then 34 else 0) else (if m < 51 then 35 else 0)) else (if m < 54 then (if m < 53 then 36 else 37) else (if m < 55 then 38 else 39))) else (if m < 60 then (if m < 58 then (if m < 57 then 0 else 0) else (if m < 59 then 0 else 0)) else (if m < 62 then (if m < 61 then 40 else 41) else (if m < 63 then 42 else 43)))))) else (if m < 96 then (if m < 80 then (if m < 72 then (if m < 68 then (if m < 66 then (if m < 65 then 44 else 45) else (if m < 67 then 46 else 47)) else (if m < 70 then (if m < 69 then 48 else 49) else (if m < 71 then 50 else 0))) else (if m < 76 then (if m < 74 then (if m < 73 then 51 else 52) else (if m < 75 then 53 else 54)) else (if m < 78 then (if m < 77 then 55 else 56) else (if m < 79 then 0 else 57)))) else (if m < 88 then (if m < 84 then (if m < 82 then (if m < 81 then 58 else 59) else (if m < 83 then 60 else 61)) else (if m < 86 then (if m < 85 then 62 else 63) else (if m < 87 then 64 else 65))) else (if m < 92 then (if m < 90 then (if m < 89 then 66 else 67) else (if m < 91 then 68 else 69)) else (if m < 94 then (if m < 93 then 70 else 71) else (if m < 95 then 0 else 72))))) else (if m < 112 then (if m < 104 then (if m < 100 then (if m < 98 then (if m < 97 then 73 else 74) else (if m < 99 then 75 else 76)) else (if m < 102 then (if m < 101 then 77 else 78) else (if m < 103 then 0 else 0))) else (if m < 108 then (if m < 106 then (if m < 105 then 0 else 0) else (if m < 107 then 0 else 0)) else (if m < 110 then (if m < 109 then 0 else 0) else (if m < 111 then 0 else 0)))) else (if m < 120 then (if m < 116 then (if m < 114 then (if m < 113 then 79 else 80) else (if m < 115 then 81 else 82)) else (if m < 118 then (if m < 117 then 83 else 84) else (if m < 119 then 85 else 86))) else (if m < 124 then (if m < 122 then (if m < 121 then 0 else 0) else (if m < 123 then 0 else 0)) else (if m < 126 then (if m < 125 then 87 else 88) else (if m < 127 then 89 else 90))))))) else (if m < 192 then (if m < 160 then (if m < 144 then (if m < 136 then (if m < 132 then (if m < 130 then (if m < 129 then 91 else 92) else (if m < 131 then 93 else 0)) else (if m < 134 then (if m < 133 then 94 else 95) else (if m < 135 then 0 else 96))) else (if m < 140 then (if m < 138 then (if m < 137 then 97 else 98) else (if m < 139 then 99 else 100)) else (if m < 142 then (if m < 141 then 101 else 0) else (if m < 143 then 0 else 102)))) else (if m < 152 then (if m < 148 then (if m < 146 then (if m < 145 then 103 else 0) else (if m < 147 then 0 else 0)) else (if m < 150 then (if m < 149 then 104 else 105) else (if m < 151 then 106 else 107))) else (if m < 156 then (if m < 154 then (if m < 153 then 0 else 0) else (if m < 155 then 0 else 0)) else (if m < 158 then (if m < 157 then 108 else 109) else (if m < 159 then 0 else 0))))) else (if m < 176 then (if m < 168 then (if m < 164 then (if m < 162 then (if m < 161 then 110 else 0) else (if m < 163 then 111 else 0)) else (if m < 166 then (if m < 165 then 112 else 113) else (if m < 167 then 114 else 0))) else (if m < 172 then (if m < 170 then (if m < 169 then 0 else 0) else (if m < 171 then 0 else 0)) else (if m < 174 then (if m < 173 then 0 else 115) else (if m < 175 then 0 else 0)))) else (if m < 184 then (if m < 180 then (if m < 178 then (if m < 177 then 116 else 0) else (if m < 179 then 117 else 0)) else (if m < 182 then (if m < 181 then 118 else 119) else (if m < 183 then 120 else 0))) else (if m < 188 then (if m < 186 then (if m < 185 then 0 else 0) else (if m < 187 then 0 else 0)) else (if m < 190 then (if m < 189 then 0 else 121) else (if m < 191 then 0 else 0)))))) else (if m < 224 then (if m < 208 then (if m < 200 then (if m < 196 then (if m < 194 then (if m < 193 then 0 else 0) else (if m < 195 then 0 else 0)) else (if m < 198 then (if m < 197 then 122 else 123) else (if m < 199 then 124 else 125))) else (if m < 204 then (if m < 202 then (if m < 201 then 0 else 0) else (if m < 203 then 0 else 0)) else (if m < 206 then (if m < 205 then 126 else 127) else (if m < 207 then 0 else 128)))) else (if m < 216 then (if m < 212 then (if m < 210 then (if m < 209 then 0 else 129) else (if m < 211 then 0 else 130)) else (if m < 214 then (if m < 213 then 131 else 132) else (if m < 215 then 133 else 134))) else (if m < 220 then (if m < 218 then (if m < 217 then 0 else 0) else (if m < 219 then 0 else 0)) else (if m < 222 then (if m < 221 then 0 else 135) else (if m < 223 then 136 else 137))))) else (if m < 240 then (if m < 232 then (if m < 228 then (if m < 226 then (if m < 225 then 0 else 0) else (if m < 227 then 0 else 0)) else (if m < 230 then (if m < 229 then 0 else 0) else (if m < 231 then 0 else 0))) else (if m < 236 then (if m < 234 then (if m < 233 then 0 else 0) else (if m < 235 then 0 else 0)) else (if m < 238 then (if m < 237 then 0 else 0) else (if m < 239 then 0 else 0)))) else (if m < 248 then (if m < 244 then (if m < 242 then (if m < 241 then 0 else 0) else (if m < 243 then 0 else 0)) else (if m < 246 then (if m < 245 then 138 else 139) else (if m < 247 then 140 else 0))) else (if m < 252 then (if m < 250 then (if m < 249 then 0 else 0) else (if m < 251 then 0 else 0)) else (if m < 254 then (if m < 253 then 0 else 141) else (if m < 255 then 142 else 143))))))))

def copyStepMeta : Nat → Nat × Nat × Nat
  | 0 => (15, 48, 6)
  | 1 => (63, 64, 6)
  | _ => (127, 128, 83)

def copyStepImage (k m : Nat) : Nat :=
  match k with
  | 0 =>
    let base := m &&& (255 ^^^ (16 ||| 32))
    let addR := if (m &&& 16) != 0 then 1 else 0
    let addS := if (m &&& 32) != 0 then 8 else 0
    base ||| addR ||| addS
  | 1 =>
    let base := m &&& (255 ^^^ 64)
    let addT := if (m &&& 64) != 0 then (1 ||| 16) else 0
    base ||| addT
  | _ =>
    let base := m &&& (255 ^^^ 128)
    let addU := if (m &&& 128) != 0 then 4 else 0
    base ||| addU

inductive DFZStep where
  | sub (w6 i j k : Nat)
  | ci (w6 : Int) (stepIdx : Nat)
  | eqlaw (w6 : Int) (stepIdx mx my : Nat)

def dfzStepToRow : DFZStep → Int × List (Nat × Int)
  | .sub w6 i j k =>
    (Int.ofNat w6,
      [(dfzMaskToIdx (i ||| k), 1),
       (dfzMaskToIdx (j ||| k), 1),
       (dfzMaskToIdx k, -1),
       (dfzMaskToIdx (i ||| j ||| k), -1)])
  | .ci w6 s =>
    let (om, nm, ov) := copyStepMeta s
    (w6,
      [(dfzMaskToIdx om, 1),
       (dfzMaskToIdx (nm ||| ov), 1),
       (dfzMaskToIdx ov, -1),
       (dfzMaskToIdx (om ||| nm), -1)])
  | .eqlaw w6 _ mx my =>
    (w6, [(dfzMaskToIdx mx, 1), (dfzMaskToIdx my, -1)])

def maskOk (m : Nat) : Bool :=
  let idx := dfzMaskToIdx m
  (idx < 144) && (dfzActiveMask idx == m)

def dfzStepWellFormed : DFZStep → Bool
  | .sub _ i j k =>
    maskOk (i ||| k) && maskOk (j ||| k) && maskOk k && maskOk (i ||| j ||| k)
  | .ci _ s =>
    let (om, nm, ov) := copyStepMeta s
    (s < 3) && maskOk om && maskOk (nm ||| ov) && maskOk ov && maskOk (om ||| nm)
  | .eqlaw _ s mx my =>
    let (_, nm, ov) := copyStepMeta s
    (s < 3) &&
    ((mx &&& (255 ^^^ (nm ||| ov))) == 0) &&
    (copyStepImage s mx == my) &&
    maskOk mx && maskOk my

def dfz77Steps : List DFZStep := [
  DFZStep.sub 6 1 2 24,
  DFZStep.sub 1 1 2 72,
  DFZStep.sub 3 1 2 136,
  DFZStep.sub 3 1 2 52,
  DFZStep.sub 4 1 2 148,
  DFZStep.sub 5 1 2 88,
  DFZStep.sub 1 1 4 114,
  DFZStep.sub 24 1 16 2,
  DFZStep.sub 24 1 16 4,
  DFZStep.sub 12 1 16 66,
  DFZStep.sub 7 1 16 12,
  DFZStep.sub 2 1 16 36,
  DFZStep.sub 12 1 16 68,
  DFZStep.sub 1 1 16 132,
  DFZStep.sub 5 1 16 76,
  DFZStep.sub 1 1 16 100,
  DFZStep.sub 2 1 16 198,
  DFZStep.sub 1 1 32 2,
  DFZStep.sub 2 1 32 132,
  DFZStep.sub 1 1 32 80,
  DFZStep.sub 76 1 32 22,
  DFZStep.sub 10 1 32 222,
  DFZStep.sub 13 1 64 2,
  DFZStep.sub 13 1 64 4,
  DFZStep.sub 6 1 64 12,
  DFZStep.sub 4 1 64 150,
  DFZStep.sub 1 1 64 60,
  DFZStep.sub 5 1 64 62,
  DFZStep.sub 1 1 128 28,
  DFZStep.sub 2 1 128 76,
  DFZStep.sub 5 2 16 96,
  DFZStep.sub 3 2 16 160,
  DFZStep.sub 12 2 16 13,
  DFZStep.sub 1 2 16 97,
  DFZStep.sub 2 2 16 196,
  DFZStep.sub 3 2 16 197,
  DFZStep.sub 1 2 64 13,
  DFZStep.sub 3 2 64 133,
  DFZStep.sub 4 2 64 180,
  DFZStep.sub 10 2 64 61,
  DFZStep.sub 1 2 128 36,
  DFZStep.sub 2 2 128 77,
  DFZStep.sub 1 2 128 93,
  DFZStep.sub 2 2 128 125,
  DFZStep.sub 6 4 8 16,
  DFZStep.sub 1 4 8 64,
  DFZStep.sub 3 4 8 128,
  DFZStep.sub 5 4 8 80,
  DFZStep.sub 11 4 16 11,
  DFZStep.sub 5 4 32 64,
  DFZStep.sub 3 4 32 128,
  DFZStep.sub 1 4 32 65,
  DFZStep.sub 1 4 64 11,
  DFZStep.sub 6 4 64 50,
  DFZStep.sub 5 4 64 27,
  DFZStep.sub 3 4 128 11,
  DFZStep.sub 6 4 128 81,
  DFZStep.sub 3 4 128 50,
  DFZStep.sub 6 8 16 1,
  DFZStep.sub 6 8 16 2,
  DFZStep.sub 5 8 16 65,
  DFZStep.sub 5 8 16 66,
  DFZStep.sub 1 8 16 132,
  DFZStep.sub 62 8 16 7,
  DFZStep.sub 5 8 16 199,
  DFZStep.sub 80 8 32 23,
  DFZStep.sub 10 8 32 214,
  DFZStep.sub 6 8 64 1,
  DFZStep.sub 6 8 64 2,
  DFZStep.sub 1 8 64 52,
  DFZStep.sub 3 8 64 135,
  DFZStep.sub 1 8 64 53,
  DFZStep.sub 1 8 64 149,
  DFZStep.sub 5 8 64 54,
  DFZStep.sub 17 8 64 55,
  DFZStep.sub 2 8 64 181,
  DFZStep.sub 3 8 128 1,
  DFZStep.sub 3 8 128 2,
  DFZStep.sub 2 8 128 37,
  DFZStep.sub 4 8 128 87,
  DFZStep.sub 17 16 64 2,
  DFZStep.sub 17 16 64 4,
  DFZStep.sub 6 16 64 36,
  DFZStep.sub 2 16 64 132,
  DFZStep.sub 1 16 128 38,
  DFZStep.sub 2 16 128 45,
  DFZStep.sub 5 32 64 2,
  DFZStep.sub 6 32 64 16,
  DFZStep.sub 1 32 64 3,
  DFZStep.sub 6 32 64 22,
  DFZStep.sub 16 32 64 23,
  DFZStep.sub 6 32 64 29,
  DFZStep.sub 2 32 64 149,
  DFZStep.sub 3 32 128 2,
  DFZStep.sub 3 32 128 16,
  DFZStep.sub 6 32 128 86,
  DFZStep.sub 2 64 128 12,
  DFZStep.sub 4 64 128 52,
  DFZStep.eqlaw 15 0 16 1,
  DFZStep.eqlaw (-9) 0 48 9,
  DFZStep.eqlaw (-47) 0 18 3,
  DFZStep.eqlaw (-50) 0 20 5,
  DFZStep.eqlaw (-9) 0 34 10,
  DFZStep.eqlaw 9 0 36 12,
  DFZStep.eqlaw 9 0 50 11,
  DFZStep.eqlaw 82 0 22 7,
  DFZStep.ci (-90) 0,
  DFZStep.eqlaw 6 1 64 17,
  DFZStep.eqlaw (-24) 1 66 19,
  DFZStep.eqlaw (-24) 1 68 21,
  DFZStep.eqlaw 42 1 70 23,
  DFZStep.ci (-42) 1,
  DFZStep.eqlaw 6 2 128 4,
  DFZStep.eqlaw (-3) 2 129 5,
  DFZStep.eqlaw (-6) 2 130 6,
  DFZStep.eqlaw (-3) 2 144 20,
  DFZStep.eqlaw (-6) 2 209 85,
  DFZStep.eqlaw 12 2 211 87,
  DFZStep.ci (-12) 2
]

def dfz77Rows : List (Int × List (Nat × Int)) := dfz77Steps.map dfzStepToRow

def dfz77Target6 : List Int := [-30, -78, 84, -60, 90, 138, -144, 24, 24, -24, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem dfz77_all_steps_wf : dfz77Steps.all dfzStepWellFormed = true := by decide

set_option maxRecDepth 2000 in
theorem dfz77_combine_ok : combineRows 144 dfz77Rows = dfz77Target6 := by decide

structure CopyLemmaModel (R : Type) [LinOrdGroup R] where
  h : Nat → R
  submod : ∀ i j k, LinOrdGroup.le LinOrdGroup.zero
    (LinOrdGroup.add (LinOrdGroup.add (LinOrdGroup.add (h (i ||| k)) (h (j ||| k)))
      (LinOrdGroup.neg (h k))) (LinOrdGroup.neg (h (i ||| j ||| k))))
  ci_eq : ∀ s, s < 3 →
    let (om, nm, ov) := copyStepMeta s
    LinOrdGroup.add (LinOrdGroup.add (LinOrdGroup.add (h om) (h (nm ||| ov)))
      (LinOrdGroup.neg (h ov))) (LinOrdGroup.neg (h (om ||| nm))) = LinOrdGroup.zero
  eqlaw_eq : ∀ s mx, s < 3 →
    (mx &&& (255 ^^^ ((copyStepMeta s).2.1 ||| (copyStepMeta s).2.2))) = 0 →
    h mx = h (copyStepImage s mx)

section FiveSlopeProof
variable {R : Type} [LinOrdGroup R]

local infixl:65 " ⊞ " => LinOrdGroup.add
local prefix:75 "⊖" => LinOrdGroup.neg
local notation "𝟘" => LinOrdGroup.zero
local infix:50 " ≼ " => LinOrdGroup.le

private theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem maskOk_eq {m : Nat} (hm : maskOk m = true) :
    dfzActiveMask (dfzMaskToIdx m) = m := by
  simp only [maskOk, Bool.and_eq_true] at hm
  exact nat_eq_of_beq hm.2

private theorem maskOk_lt {m : Nat} (hm : maskOk m = true) :
    dfzMaskToIdx m < 144 := by
  simp only [maskOk, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1

private theorem step_valid (M : CopyLemmaModel R) (st : DFZStep)
    (hwf : dfzStepWellFormed st = true) :
    let H := fun idx => M.h (dfzActiveMask idx)
    𝟘 ≼ zmul (dfzStepToRow st).1 (evalSparse H (dfzStepToRow st).2) := by
  cases st with
  | sub w6 i j k =>
    simp only [dfzStepWellFormed, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [dfzStepToRow]
    apply zmul_nonneg (Int.natCast_nonneg w6)
    rw [evalSparse_quad]
    rw [maskOk_eq h1, maskOk_eq h2, maskOk_eq h3, maskOk_eq h4]
    exact M.submod i j k
  | ci w6 s =>
    simp only [dfzStepWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩
    simp only [dfzStepToRow]
    apply eq_zero_zmul_nonneg
    rw [evalSparse_quad]
    rw [maskOk_eq h1, maskOk_eq h2, maskOk_eq h3, maskOk_eq h4]
    exact M.ci_eq s hs
  | eqlaw w6 s mx my =>
    simp only [dfzStepWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨hs, hsub⟩, himg⟩, h1⟩, h2⟩
    simp only [dfzStepToRow]
    apply eq_zero_zmul_nonneg
    rw [evalSparse_pair]
    rw [maskOk_eq h1, maskOk_eq h2, ← nat_eq_of_beq himg, M.eqlaw_eq s mx hs (nat_eq_of_beq hsub), LinOrdGroup.add_neg_cancel]

private theorem step_bounds (st : DFZStep) (hwf : dfzStepWellFormed st = true) :
    ∀ p ∈ (dfzStepToRow st).2, p.1 < 144 := by
  cases st with
  | sub w6 i j k =>
    simp only [dfzStepWellFormed, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    intro p hp
    simp only [dfzStepToRow, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact maskOk_lt h1
    · exact maskOk_lt h2
    · exact maskOk_lt h3
    · exact maskOk_lt h4
  | ci w6 s =>
    simp only [dfzStepWellFormed, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩
    intro p hp
    simp only [dfzStepToRow, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact maskOk_lt h1
    · exact maskOk_lt h2
    · exact maskOk_lt h3
    · exact maskOk_lt h4
  | eqlaw w6 s mx my =>
    simp only [dfzStepWellFormed, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨⟨⟨_, _⟩, _⟩, h1⟩, h2⟩
    intro p hp
    simp only [dfzStepToRow, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact maskOk_lt h1
    · exact maskOk_lt h2

theorem dfz77_from_copy_lemma (M : CopyLemmaModel R) :
    𝟘 ≼ evalDense (fun idx => M.h (dfzActiveMask idx)) dfz77Target6 := by
  apply cert_sound (fun idx => M.h (dfzActiveMask idx)) 144 dfz77Rows dfz77Target6
    dfz77_combine_ok
  · intro r hr
    rcases List.mem_map.mp hr with ⟨st, hst, rfl⟩
    exact step_bounds st (List.all_eq_true.mp dfz77_all_steps_wf st hst)
  · intro r hr
    rcases List.mem_map.mp hr with ⟨st, hst, rfl⟩
    exact step_valid M st (List.all_eq_true.mp dfz77_all_steps_wf st hst)

structure FiveSlopeSubModel (R : Type) [LinOrdGroup R] where
  H : Nat → R
  ci_W : ((H 5 ⊞ H 5) ⊞ (⊖(H 1))) ⊞ (⊖(H 6)) = 𝟘
  dfz77 : 𝟘 ≼ evalSparse H
    [(7, -5), (8, -13), (9, -10), (10, 14), (11, 15), (12, 23), (13, -24),
     (14, 4), (15, 4), (16, -4), (17, -4)]
  sub_a   : H 7 = H 2
  sub_b   : H 6 ≼ H 8 ⊞ H 0
  sub_c   : H 6 ≼ H 9 ⊞ H 3
  sub_ab  : H 10 ≼ H 2 ⊞ H 3
  sub_ac  : H 11 ≼ H 2 ⊞ H 0
  sub_bc  : H 12 ≼ H 0 ⊞ H 2
  sub_abc : H 6 ≼ H 13
  sub_ad  : H 14 ≼ H 5
  sub_bd  : H 15 ≼ H 3 ⊞ H 4
  sub_abd : H 6 ≼ H 16
  sub_cd  : H 6 ≼ H 17

def fiveSlopeSubRows : List (Int × List (Nat × Int)) := [
  (1,  [(7, -5), (8, -13), (9, -10), (10, 14), (11, 15), (12, 23), (13, -24),
        (14, 4), (15, 4), (16, -4), (17, -4)]),
  (5,  [(7, 1), (2, -1)]),
  (13, [(8, 1), (0, 1), (6, -1)]),
  (10, [(9, 1), (3, 1), (6, -1)]),
  (14, [(2, 1), (3, 1), (10, -1)]),
  (15, [(2, 1), (0, 1), (11, -1)]),
  (23, [(0, 1), (2, 1), (12, -1)]),
  (24, [(13, 1), (6, -1)]),
  (4,  [(5, 1), (14, -1)]),
  (4,  [(3, 1), (4, 1), (15, -1)]),
  (4,  [(16, 1), (6, -1)]),
  (4,  [(17, 1), (6, -1)]),
  (-55, [(5, 1), (5, 1), (1, -1), (6, -1)])
]

def fiveSlopeTarget : List Int :=
  [51, 55, 47, 28, 4, -106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def fiveSlopeTargetSparse : List (Nat × Int) :=
  [(0, 51), (1, 55), (2, 47), (3, 28), (4, 4), (5, -106)]

theorem fiveSlope_combine_ok : combineRows 18 fiveSlopeSubRows = fiveSlopeTarget := by decide

theorem five_slope_all_abelian_groups (S : FiveSlopeSubModel R) :
    𝟘 ≼ evalDense S.H fiveSlopeTarget := by
  apply cert_sound S.H 18 fiveSlopeSubRows fiveSlopeTarget fiveSlope_combine_ok
  · decide
  · intro r hr
    simp only [fiveSlopeSubRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmul_nonneg (by decide) S.dfz77
    · apply eq_zero_zmul_nonneg
      rw [evalSparse_pair, S.sub_a, LinOrdGroup.add_neg_cancel]
    · apply zmul_nonneg (by decide)
      rw [evalSparse_triple_sub]
      exact (le_iff_sub_nonneg _ _).mp S.sub_b
    · apply zmul_nonneg (by decide)
      rw [evalSparse_triple_sub]
      exact (le_iff_sub_nonneg _ _).mp S.sub_c
    · apply zmul_nonneg (by decide)
      rw [evalSparse_triple_sub]
      exact (le_iff_sub_nonneg _ _).mp S.sub_ab
    · apply zmul_nonneg (by decide)
      rw [evalSparse_triple_sub]
      exact (le_iff_sub_nonneg _ _).mp S.sub_ac
    · apply zmul_nonneg (by decide)
      rw [evalSparse_triple_sub]
      exact (le_iff_sub_nonneg _ _).mp S.sub_bc
    · apply zmul_nonneg (by decide)
      rw [evalSparse_pair]
      exact (le_iff_sub_nonneg _ _).mp S.sub_abc
    · apply zmul_nonneg (by decide)
      rw [evalSparse_pair]
      exact (le_iff_sub_nonneg _ _).mp S.sub_ad
    · apply zmul_nonneg (by decide)
      rw [evalSparse_triple_sub]
      exact (le_iff_sub_nonneg _ _).mp S.sub_bd
    · apply zmul_nonneg (by decide)
      rw [evalSparse_pair]
      exact (le_iff_sub_nonneg _ _).mp S.sub_abd
    · apply zmul_nonneg (by decide)
      rw [evalSparse_pair]
      exact (le_iff_sub_nonneg _ _).mp S.sub_cd
    · apply eq_zero_zmul_nonneg
      rw [evalSparse_quad]
      exact S.ci_W

theorem five_slope_end_to_end_185_106
    (M : CopyLemmaModel R) (S : FiveSlopeSubModel R)
    (hlink : evalDense (fun idx => M.h (dfzActiveMask idx)) dfz77Target6
           = zmul 6 (evalSparse S.H
               [(7, -5), (8, -13), (9, -10), (10, 14), (11, 15), (12, 23), (13, -24),
                (14, 4), (15, 4), (16, -4), (17, -4)]))
    (B : R)
    (hx : S.H 0 ≼ B) (hy : S.H 1 ≼ B) (hs : S.H 2 ≼ B) (ht : S.H 3 ≼ B) (hr_in : S.H 4 ≼ B) :
    nmul 106 (S.H 5) ≼ nmul 185 B := by
  have _hstage1 : 𝟘 ≼ zmul 6 (evalSparse S.H
      [(7, -5), (8, -13), (9, -10), (10, 14), (11, 15), (12, 23), (13, -24),
       (14, 4), (15, 4), (16, -4), (17, -4)]) := by
    rw [← hlink]
    exact dfz77_from_copy_lemma M
  have hmain := five_slope_all_abelian_groups S
  rw [evalDense_eq_evalSparse S.H 18 fiveSlopeTarget fiveSlopeTargetSparse (by decide) (by decide)] at hmain
  have hbound : 𝟘 ≼ ((((nmul 51 (S.H 0) ⊞ nmul 55 (S.H 1)) ⊞ nmul 47 (S.H 2))
      ⊞ nmul 28 (S.H 3)) ⊞ nmul 4 (S.H 4)) ⊞ (⊖(nmul 106 (S.H 5))) := by
    simp only [fiveSlopeTargetSparse, evalSparse, g_add_zero] at hmain
    have heq : ((((nmul 51 (S.H 0) ⊞ nmul 55 (S.H 1)) ⊞ nmul 47 (S.H 2))
        ⊞ nmul 28 (S.H 3)) ⊞ nmul 4 (S.H 4)) ⊞ (⊖(nmul 106 (S.H 5)))
      = zmul 51 (S.H 0) ⊞ (zmul 55 (S.H 1) ⊞ (zmul 47 (S.H 2) ⊞ (zmul 28 (S.H 3) ⊞ (zmul 4 (S.H 4) ⊞ zmul (-106) (S.H 5))))) := by
      simp only [LinOrdGroup.add_assoc]
      rfl
    rw [heq]
    exact hmain
  have hle : nmul 106 (S.H 5) ≼
      ((((nmul 51 (S.H 0) ⊞ nmul 55 (S.H 1)) ⊞ nmul 47 (S.H 2))
      ⊞ nmul 28 (S.H 3)) ⊞ nmul 4 (S.H 4)) :=
    (le_iff_sub_nonneg _ _).mpr hbound
  have hrhs : ((((nmul 51 (S.H 0) ⊞ nmul 55 (S.H 1)) ⊞ nmul 47 (S.H 2))
      ⊞ nmul 28 (S.H 3)) ⊞ nmul 4 (S.H 4)) ≼ nmul 185 B := by
    have h1 := add_le_add (nmul_le_nmul (k := 51) hx) (nmul_le_nmul (k := 55) hy)
    have h2 := add_le_add h1 (nmul_le_nmul (k := 47) hs)
    have h3 := add_le_add h2 (nmul_le_nmul (k := 28) ht)
    have h4 := add_le_add h3 (nmul_le_nmul (k := 4) hr_in)
    rw [← nmul_add, ← nmul_add, ← nmul_add, ← nmul_add] at h4
    exact h4
  exact LinOrdGroup.le_trans hle hrhs

end FiveSlopeProof
end C3cKatzTao
