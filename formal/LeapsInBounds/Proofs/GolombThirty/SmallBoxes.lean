module
public import LeapsInBounds.Proofs.GolombThirty.Search

@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty
open Search

def fixed2 : Assignment := fun i => match i.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 4
  | 3 => some 12
  | 26 => some 614
  | 27 => some 623
  | 28 => some 628
  | 29 => some 630
  | _ => none

def box2 : Box := fun i => match i.val with
  | 11 => (223,224)
  | 18 => (405,406)
  | _ => (0,630)

private def tree2 : Tree :=
  .split 11 [(223, .split 18 [(405, .collision 0 18 11 28), (406, .collision 1 18 11 28)]), (224, .split 18 [(405, .collision 1 18 11 28), (406, .collision 0 18 11 29)])]
/-- 2 projected marks, 7 branch and collision nodes. -/
theorem no_box2 {x : Fin 30 → Int} (hx : Proper x) (hb : Within x box2)
    (ha : Agrees x fixed2) : False :=
  impossible hx hb ha (t := tree2) (fuel := 3) (by decide)

def fixed3 : Assignment := fun i => match i.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 7
  | 3 => some 11
  | 26 => some 616
  | 27 => some 625
  | 28 => some 628
  | 29 => some 630
  | _ => none

def box3 : Box := fun i => match i.val with
  | 9 => (178,183)
  | 10 => (195,200)
  | 12 => (246,252)
  | 17 => (377,383)
  | 19 => (428,432)
  | 20 => (447,452)
  | _ => (0,630)

private def tree3 : Tree :=
  .split 19 [(428, .split 10 [(195, .collision 2 19 10 26), (196, .split 9 [(178, .split 20 [(447, .collision 0 20 9 27), (448, .collision 1 20 9 27), (449, .collision 3 20 9 26), (450, .collision 0 20 9 28), (451, .collision 1 20 9 28), (452, .collision 0 20 9 29)]), (179, .split 20 [(447, .collision 1 20 9 27), (448, .collision 3 20 9 26), (449, .collision 0 20 9 28), (450, .collision 1 20 9 28), (451, .collision 0 20 9 29), (452, .collision 1 20 9 29)]), (180, .split 20 [(447, .collision 3 20 9 26), (448, .collision 0 20 9 28), (449, .collision 1 20 9 28), (450, .collision 0 20 9 29), (451, .collision 1 20 9 29), (452, .collision 2 20 9 27)]), (181, .split 20 [(447, .collision 0 20 9 28), (448, .collision 1 20 9 28), (449, .collision 0 20 9 29), (450, .collision 1 20 9 29), (451, .collision 2 20 9 27), (452, .split 12 [(246, .split 17 [(377, .collision 0 10 9 17), (378, .collision 10 17 12 19), (379, .collision 0 17 12 27), (380, .collision 1 17 12 27), (381, .collision 3 10 10 17), (382, .collision 0 17 12 28), (383, .collision 1 17 12 28)]), (247, .collision 0 12 9 19), (248, .collision 1 12 9 19), (249, .split 17 [(377, .collision 0 10 9 17), (378, .collision 3 17 12 26), (379, .collision 0 17 12 28), (380, .collision 1 17 12 28), (381, .collision 3 10 10 17), (382, .collision 1 17 12 29), (383, .collision 2 17 12 27)]), (250, .collision 12 20 19 29), (251, .split 17 [(377, .collision 0 10 9 17), (378, .collision 1 17 12 28), (379, .collision 0 17 12 29), (380, .collision 1 17 12 29), (381, .collision 3 10 10 17), (382, .collision 9 17 12 20), (383, .collision 9 19 17 29)]), (252, .collision 12 20 19 28)])]), (182, .collision 9 26 10 29), (183, .split 17 [(377, .split 12 [(246, .collision 1 12 9 19), (247, .collision 10 17 12 19), (248, .collision 0 17 12 27), (249, .collision 1 17 12 27), (250, .collision 3 17 12 26), (251, .collision 0 17 12 28), (252, .collision 2 12 9 19)]), (378, .collision 1 10 9 17), (379, .collision 0 10 9 17), (380, .collision 9 19 17 27), (381, .collision 3 10 10 17), (382, .split 12 [(246, .collision 1 12 9 19), (247, .collision 1 17 12 28), (248, .collision 0 17 12 29), (249, .collision 1 17 12 29), (250, .collision 2 17 12 27), (251, .split 20 [(447, .collision 0 20 9 29), (448, .collision 1 20 9 29), (449, .collision 2 20 9 27), (450, .collision 9 17 12 20), (451, .collision 12 20 19 28), (452, .collision 2 20 9 28)]), (252, .collision 2 12 9 19)]), (383, .collision 9 19 17 28)])]), (197, .collision 0 19 10 27), (198, .collision 1 19 10 27), (199, .collision 3 19 10 26), (200, .collision 0 19 10 28)]), (429, .split 10 [(195, .split 9 [(178, .split 20 [(447, .collision 0 20 9 27), (448, .collision 1 20 9 27), (449, .collision 3 20 9 26), (450, .collision 0 20 9 28), (451, .collision 1 20 9 28), (452, .collision 0 20 9 29)]), (179, .split 20 [(447, .collision 1 20 9 27), (448, .collision 3 20 9 26), (449, .collision 0 20 9 28), (450, .collision 1 20 9 28), (451, .collision 0 20 9 29), (452, .collision 1 20 9 29)]), (180, .split 20 [(447, .collision 3 20 9 26), (448, .collision 0 20 9 28), (449, .collision 1 20 9 28), (450, .collision 0 20 9 29), (451, .collision 1 20 9 29), (452, .collision 2 20 9 27)]), (181, .collision 9 26 10 29), (182, .split 17 [(377, .collision 0 10 9 17), (378, .collision 9 19 17 27), (379, .collision 3 10 10 17), (380, .split 12 [(246, .collision 1 17 12 27), (247, .collision 0 12 9 19), (248, .collision 1 12 9 19), (249, .collision 1 17 12 28), (250, .collision 0 17 12 29), (251, .collision 1 17 12 29), (252, .collision 2 17 12 27)]), (381, .collision 9 19 17 28), (382, .collision 10 19 17 26), (383, .collision 2 10 10 17)]), (183, .collision 9 26 10 28)]), (196, .collision 0 19 10 27), (197, .collision 1 19 10 27), (198, .collision 3 19 10 26), (199, .collision 0 19 10 28), (200, .collision 1 19 10 28)]), (430, .split 10 [(195, .collision 0 19 10 27), (196, .collision 1 19 10 27), (197, .collision 3 19 10 26), (198, .collision 0 19 10 28), (199, .collision 1 19 10 28), (200, .collision 0 19 10 29)]), (431, .split 10 [(195, .collision 1 19 10 27), (196, .collision 3 19 10 26), (197, .collision 0 19 10 28), (198, .collision 1 19 10 28), (199, .collision 0 19 10 29), (200, .collision 1 19 10 29)]), (432, .split 10 [(195, .collision 3 19 10 26), (196, .collision 0 19 10 28), (197, .collision 1 19 10 28), (198, .collision 0 19 10 29), (199, .collision 1 19 10 29), (200, .collision 2 19 10 27)])]
/-- 6 projected marks, 159 branch and collision nodes. -/
theorem no_box3 {x : Fin 30 → Int} (hx : Proper x) (hb : Within x box3)
    (ha : Agrees x fixed3) : False :=
  impossible hx hb ha (t := tree3) (fuel := 7) (by decide)

end LeapsInBounds.Proofs.GolombThirty
