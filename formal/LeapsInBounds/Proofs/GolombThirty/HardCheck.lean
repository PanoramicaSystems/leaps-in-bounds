module
public import LeapsInBounds.Proofs.GolombThirty.NoTree

@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Hard

/-- Outer four marks at each end of the remaining oriented case. -/
def positions : List NoTree.Position := [(0,0), (1,1), (2,4), (3,10), (26,615), (27,623), (28,628), (29,630)]

/-- Integer intervals obtained from the individually checked LP witnesses. -/
def box (i : Fin 30) : Int × Int :=
  match i.val with
  | 4 => (22,47)
  | 5 => (62,85)
  | 6 => (98,116)
  | 7 => (126,141)
  | 8 => (146,167)
  | 9 => (167,188)
  | 10 => (188,209)
  | 11 => (211,239)
  | 12 => (239,268)
  | 13 => (264,291)
  | 14 => (289,315)
  | 15 => (313,339)
  | 16 => (337,364)
  | 17 => (360,388)
  | 18 => (390,416)
  | 19 => (418,440)
  | 20 => (439,460)
  | 21 => (461,482)
  | 22 => (487,503)
  | 23 => (512,531)
  | 24 => (542,566)
  | 25 => (581,604)
  | _ => (0,630)

def unresolved : List (Fin 30) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def exhausted : Bool := NoTree.exhaust 23 box positions unresolved

/-- This implication needs no execution of the 22-variable search. -/
theorem impossible {x : Fin 30 → Int} (hx : Proper x) (hb : Search.Within x box)
    (hs : ∀ p ∈ positions, p.2 = x p.1) (hc : exhausted = true) : False :=
  NoTree.impossible hx hb positions hs unresolved 23 hc

end LeapsInBounds.Proofs.GolombThirty.Hard
