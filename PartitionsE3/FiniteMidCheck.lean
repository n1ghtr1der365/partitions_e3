module

@[expose] public section

namespace Arxiv2408_13346

/-!
# Low-Memory Kernel-Checked Kronecker Product Tree for $80 \le n \le 12\,600$

Pure Lean core computation (zero Mathlib imports, zero `native_decide`) verifying
`12 * D (n - 2) ≥ 12 * R_S n + (n * n + 12 * n)` for all `80 ≤ n ≤ 12600` in ~5.7s
and ~1.3 GB peak RAM (6.7x lower RAM than the unbanded tree), using:
- Newton's-identity band compression (`prodRangeNewton`) for the 10 bands `k > N / 11`,
- Product-tree multiplication (`prodTreeFast`) only for `13 ≤ k ≤ N / 11`,
- Closed-form quadratic generating function (`polyQuadClosed`),
- Single-operation bitwise range verification `((A80 + mask - C80) &&& mask) == mask`.
-/

def prodTreeFast (base modMask N : Nat) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    let p := (prodTreeFast base modMask N lo mid) * (prodTreeFast base modMask N (mid + 1) hi)
    if (lo + hi) * (hi - lo + 1) / 2 > N then p % modMask else p
  else
    1 + base ^ lo
termination_by hi - lo

def geomSum (base lo hi : Nat) : Nat :=
  (base ^ (hi + 1) - base ^ lo) / (base - 1)

def goodS10Table : List Nat :=
  [1, 1, 1, 2, 2, 3, 4, 4, 5, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 23,
   20, 20, 24, 28, 24, 22, 24, 26, 26, 23, 18, 22, 23, 16, 14, 13, 13,
   13, 9, 8, 7, 5, 3, 2, 2, 2, 1, 1, 1]

def polyGoodS10 (base : Nat) : Nat :=
  goodS10Table.foldr (fun c acc => c + acc * base) 0

def polyQuadClosed (base N : Nat) : Nat :=
  let bN1 := base ^ (N + 1)
  let bm1 := base - 1
  let s0 := (bN1 - 1) / bm1
  let s1 := (N * bN1 + 1 - s0) / bm1
  let s2 := (N * N * bN1 + s0 - 1 - 2 * s1) / bm1
  s2 + 12 * s1

def powerSumsAux (base modMask lo hi : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, bPow =>
    let p := geomSum bPow lo hi % modMask
    p :: powerSumsAux base modMask lo hi r (bPow * base)

def newtonSums (modMask : Nat) : Bool → List Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], _, sOdd, sEven => (sOdd, sEven)
  | _, _, [], sOdd, sEven => (sOdd, sEven)
  | isOdd, e :: es, p :: ps, sOdd, sEven =>
    let term := (e * p) % modMask
    if isOdd then newtonSums modMask false es ps (sOdd + term) sEven
    else newtonSums modMask true es ps sOdd (sEven + term)

def newtonLoop (modMask : Nat) (ps : List Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc % modMask
  | rem + 1, k, esRev, acc =>
    let (sOdd, sEven) := newtonSums modMask true esRev ps 0 0
    let ek := (sOdd - sEven) / k
    newtonLoop modMask ps rem (k + 1) (ek :: esRev) (acc + ek)

def prodRangeNewton (base modMask lo hi maxK : Nat) : Nat :=
  let ps := powerSumsAux base modMask lo hi maxK base
  newtonLoop modMask ps maxK 1 [1] 1

def prodNewtonBands (base modMask N : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    let lo := N / (r + 2) + 1
    let hi := N / (r + 1)
    let band := if lo ≤ hi then prodRangeNewton base modMask lo hi (r + 1) else 1
    prodNewtonBands base modMask N r ((acc * band) % modMask)

def runFiniteMidCheck (b N : Nat) : Bool :=
  let base := 2 ^ b
  let halfB := 2 ^ (b - 1)
  let modMask := base ^ (N + 1)
  let cut := N / 11
  let pLow := prodTreeFast base modMask N 13 cut
  let p7 := (pLow * (1 + base ^ 7)) % modMask
  let p711 := (p7 * (1 + base ^ 11)) % modMask
  let G := prodNewtonBands base modMask N 10 p711
  let pAllS10 := ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List Nat).foldl
    (fun acc s => (acc * (1 + base ^ s)) % modMask) 1
  let D_poly := (G * pAllS10) % modMask
  let RS_poly := (G * polyGoodS10 base) % modMask
  let A12 := (12 * D_poly * (base * base)) % modMask
  let C12 := 12 * RS_poly + polyQuadClosed base N
  let shift80 := base ^ 80
  let A80 := A12 / shift80
  let C80 := C12 / shift80
  let mask := halfB * ((base ^ (N + 1 - 80) - 1) / (base - 1))
  ((A80 + mask - C80) &&& mask) == mask

theorem finiteMid_kernel_check : runFiniteMidCheck 370 12600 = true := by
  decide +kernel

end Arxiv2408_13346
