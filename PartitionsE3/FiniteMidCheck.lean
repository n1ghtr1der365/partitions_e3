module

@[expose] public section

namespace Arxiv2408_13346

/-!
# Low-Memory Kernel-Checked Kronecker Product for $80 \le n \le 12\,600$

Pure Lean core computation (zero Mathlib imports, zero `native_decide`) verifying
`12 * D (n - 2) ≥ 12 * R_S n + (n * n + 12 * n)` for all `80 ≤ n ≤ 12600` in both
Lean 4 and `con-ron --verified` (~2.2 GB peak RAM, ~39s in `con-ron`), using:
- Shift-and-add (`shiftLoop`) for `13 ≤ k ≤ N / 11` (avoiding quadratic `Nat.mod` and `Nat.pow`),
- Newton's-identity band compression (`prodRangeNewton`) for the 10 bands `k > N / 11`,
- Bitwise truncation `&&& maskLo` (`maskLo = (1 <<< (b * (N + 1))) - 1`) and `>>> (80 * b)`,
- Closed-form quadratic generating function (`polyQuadClosed`),
- Single-operation bitwise range verification `((A80 + mask - C80) &&& mask) == mask`.
-/

def shiftLoop (b maskLo : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let acc' := (acc + (acc <<< (k * b))) &&& maskLo
    shiftLoop b maskLo n (k + 1) acc'

def geomSumPow2 (s lo hi : Nat) : Nat :=
  ((1 <<< ((hi + 1) * s)) - (1 <<< (lo * s))) / ((1 <<< s) - 1)

def goodS10Table : List Nat :=
  [1, 1, 1, 2, 2, 3, 4, 4, 5, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 23,
   20, 20, 24, 28, 24, 22, 24, 26, 26, 23, 18, 22, 23, 16, 14, 13, 13,
   13, 9, 8, 7, 5, 3, 2, 2, 2, 1, 1, 1]

def polyGoodS10 (b : Nat) : Nat :=
  goodS10Table.foldr (fun c acc => c + (acc <<< b)) 0

def polyQuadClosed (b N : Nat) : Nat :=
  let bN1 := 1 <<< (b * (N + 1))
  let bm1 := (1 <<< b) - 1
  let s0 := (bN1 - 1) / bm1
  let s1 := (N * bN1 + 1 - s0) / bm1
  let s2 := (N * N * bN1 + s0 - 1 - 2 * s1) / bm1
  s2 + 12 * s1

def powerSumsAux (b maskLo lo hi : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, s =>
    let p := geomSumPow2 s lo hi &&& maskLo
    p :: powerSumsAux b maskLo lo hi r (s + b)

def newtonSums (maskLo : Nat) : Bool → List Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], _, sOdd, sEven => (sOdd, sEven)
  | _, _, [], sOdd, sEven => (sOdd, sEven)
  | isOdd, e :: es, p :: ps, sOdd, sEven =>
    let term := (e * p) &&& maskLo
    if isOdd then newtonSums maskLo false es ps (sOdd + term) sEven
    else newtonSums maskLo true es ps sOdd (sEven + term)

def newtonLoop (maskLo : Nat) (ps : List Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc &&& maskLo
  | rem + 1, k, esRev, acc =>
    let (sOdd, sEven) := newtonSums maskLo true esRev ps 0 0
    let ek := (sOdd - sEven) / k
    newtonLoop maskLo ps rem (k + 1) (ek :: esRev) (acc + ek)

def prodRangeNewton (b maskLo lo hi maxK : Nat) : Nat :=
  let ps := powerSumsAux b maskLo lo hi maxK b
  newtonLoop maskLo ps maxK 1 [1] 1

def prodNewtonBands (b maskLo N : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    let lo := N / (r + 2) + 1
    let hi := N / (r + 1)
    let band := if lo ≤ hi then prodRangeNewton b maskLo lo hi (r + 1) else 1
    prodNewtonBands b maskLo N r ((acc * band) &&& maskLo)

def runFiniteMidCheck (b N : Nat) : Bool :=
  let maskLo := (1 <<< (b * (N + 1))) - 1
  let cut := N / 11
  let pLow := shiftLoop b maskLo (cut + 1 - 13) 13 1
  let p7 := (pLow + (pLow <<< (7 * b))) &&& maskLo
  let p711 := (p7 + (p7 <<< (11 * b))) &&& maskLo
  let G := prodNewtonBands b maskLo N 10 p711
  let D_poly := ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List Nat).foldl
    (fun acc s => (acc + (acc <<< (s * b))) &&& maskLo) G
  let RS_poly := (G * polyGoodS10 b) &&& maskLo
  let A12 := ((12 * D_poly) <<< (2 * b)) &&& maskLo
  let C12 := 12 * RS_poly + polyQuadClosed b N
  let A80 := A12 >>> (80 * b)
  let C80 := C12 >>> (80 * b)
  let mask := (((1 <<< (b * (N + 1 - 80))) - 1) / ((1 <<< b) - 1)) <<< (b - 1)
  ((A80 + mask - C80) &&& mask) == mask

theorem finiteMid_kernel_check : runFiniteMidCheck 370 12600 = true := by
  decide +kernel

end Arxiv2408_13346
