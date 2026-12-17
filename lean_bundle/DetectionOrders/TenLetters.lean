/- A finite certificate only. Lean 4.34.1. No mathlib, external compiler or
   oracle required. Each test reduces an explicit closed proposition.
   A zero in the reported order pair means no discrepancy through degree 4.
   See DetectionOrders.TenLettersAnalytic for the formal analytic bridge,
   the lower bound, and the exact theorem q_2 = 10. -/
import Init

namespace TenLetters
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def rows : List (List Int) := [
  [0,-1,0,0,1,1,-1,-1,1,0],
  [1,0,2,-1,0,1,1,-1,-1,-2],
  [0,-2,0,0,0,-1,2,0,0,1],
  [0,1,0,0,-2,0,0,1,0,0],
  [-1,0,0,2,0,2,-2,0,-1,0],
  [-1,-1,1,0,-2,0,1,1,1,0],
  [1,-1,-2,0,2,-1,0,1,0,0],
  [1,1,0,-1,0,-1,-1,0,2,-1],
  [-1,1,0,0,1,-1,0,-2,0,2],
  [0,2,-1,0,0,0,0,1,-2,0]]

def atCell (i j : Nat) : Int := ((rows[i]?).getD [])[j]?.getD 0
def letters := List.range 10
def pairs := letters.flatMap fun i => letters.map (fun j => (i,j))

def valid : Bool :=
  rows.length == 10 && rows.all (fun r => r.length == 10 && r.sum == 0) &&
  pairs.all (fun (i,j) => atCell i j == -atCell j i && (atCell i j).natAbs <= 2)

theorem table_ok : valid = true := by decide +kernel

def bit (f : List Nat) (i : Nat) : Nat := f[i]?.getD 2
def block (f : List Nat) (a : Nat) :=
  pairs.filter fun (i,j) => 2 * bit f i + bit f j == a

def powerSum (l : List (Nat × Nat)) (r : Nat) : Int :=
  (l.map fun (i,j) => (atCell i j)^r).sum

def changes (f : List Nat) (r : Nat) : Bool :=
  (List.range 4).any fun a => 4 * powerSum (block f a) r != powerSum pairs r

def cert (f : List Nat) (even odd : Nat) : Bool :=
  f.length == 10 && f.all (fun a => a == 0 || a == 1) && f.sum == 5 &&
  !(changes f 0) && !(changes f 1) &&
  ((if changes f 2 then 2 else if changes f 4 then 4 else 0 : Nat) == even) &&
  ((if changes f 3 then 3 else 0 : Nat) == odd)

theorem profile_2_0 : cert [1,0,0,0,0,1,0,1,1,1] 2 0 = true := by decide +kernel
theorem profile_2_3 : cert [1,0,0,0,0,0,1,1,1,1] 2 3 = true := by decide +kernel
theorem profile_4_0 : cert [1,1,0,0,0,1,0,1,1,0] 4 0 = true := by decide +kernel
theorem profile_4_3 : cert [1,1,1,0,0,0,0,1,1,0] 4 3 = true := by decide +kernel
theorem profile_0_0 : cert [1,0,0,0,1,1,0,0,1,1] 0 0 = true := by decide +kernel
theorem profile_0_3 : cert [1,0,0,0,1,0,0,1,1,1] 0 3 = true := by decide +kernel

#print axioms table_ok
#print axioms profile_0_0
#print axioms profile_0_3
#print axioms profile_2_0
#print axioms profile_2_3
#print axioms profile_4_0
#print axioms profile_4_3
end TenLetters
