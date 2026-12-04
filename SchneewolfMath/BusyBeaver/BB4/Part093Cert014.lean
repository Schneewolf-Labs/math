import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1499M : Machine 4 := unpackMachine4 719656677
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330c8c0e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 783656677
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3230380fd0f073c13f070fd
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 847656677
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033c3f4fc103f4c320f040c1c3040fc00c003cc3f33c1
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 911656677
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccc32ff040fdc3f4c0e
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 1103656677
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc3230380fdcf04fc1c3f4cc103070c103f003000f303cc3f03c1
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 111656677
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3f4c3230fbfc10f073c13f040fd
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 175656677
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3230f80fd3f07fc1c3f43c103070c1c3f003000f00fcc0073c1
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 239656677
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c133040fc00c003cc0f30fc
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f80fdcf04fc1ff070fd
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 303656677
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00cc32ff040fdc3f4c3e
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 495656677
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 559656677
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f4c3230f80c100c003c03f03c1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 815656677
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3f4c3230fbfc10f073c13f040fd
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 943656677
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303f4c3230f80c100c003c03f03c1
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 1071656677
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc3303f4c3230fbcfc03040fc00c003c33f03c1
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1295664677
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10030700c13030403fcc0ff0003c000c30030c00f0c3fc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f03f230fc830cec03f430320ff073fc1003f403f2
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 2575664677
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc133f0400c1c03040fc1c0ff0c3fc000c0003c00ff30001
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003cc3f20c33b30ce0c0c803f2cff0400fdc03f703f2
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3855664677
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f04cfc1c0304c0c103f0703fc30ff3003c000c0003c00ff000c1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f03f230fc830cec00c83032cff0400fdc03f403f2
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 7695664677
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3003c00fd0c0c803f200ff000c1000c03030000f00fc1
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 8975664677
noncomputable def c1517tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x189b2debcd024ec000334189b00ebcd024ec03af3400022deb9bc00000000600002000048c000803ae6f189b0000cd0
noncomputable def c1517tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75bc8049362deb4e40000000c80493600eb4e46258000139093600004e4625803ad3918962deb4e4
noncomputable def c1517tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634361134288) c1517tlll c1517tllr
noncomputable def c1517tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b120052d058963d6f5a524d8f5bd6958961d6f5a50008001d69589600075a524d8001d6949361d6f5a5
noncomputable def c1517tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x875bd7366c4bd74b410126f5d2d040499d74b4101260052d052c49d74b419b1275d2d052c4bd74b41
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664087767873) c1517tlrl c1517tlrr
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64418305) c1517tll c1517tlr
noncomputable def c1517trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b12f5e59640499d796594b12f5e59652c49d796594b1200659666c48019659012600659666c49d79659
noncomputable def c1517trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x126001e0b92c4800782e9b12001e0b800000eb79201120000e092c480003829b120000e080002deb792
noncomputable def c1517trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19794466393) c1517trll c1517trlr
noncomputable def c1517trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12603adec92c480eb7b29b1203adeca6c4bd6f82e9b1275be0b80499d6f82e4b12f5be0b8049bd6f82e
noncomputable def c1517trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24e0b7ae8fc93800eba3f6260b7ae8fc9380000a1f9b12b7adec8049adeb7b26260000287d89800eba3f
noncomputable def c1517trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289746298802) c1517trrl c1517trrr
noncomputable def c1517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289729013806) c1517trl c1517trr
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601290189) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1eb79d6f5bd603ac0038000), (unpackWindows 7 3 5 0x24c936312c9b1296240020000), c1517t⟩
theorem c1517tlll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlll.values = true := by
  decide +kernel
theorem c1517tllr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tllr.values = true := by
  decide +kernel
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634361134288) c1517tlll c1517tllr (by decide +kernel) c1517tlll_closed c1517tllr_closed
theorem c1517tlrl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlrl.values = true := by
  decide +kernel
theorem c1517tlrr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlrr.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664087767873) c1517tlrl c1517tlrr (by decide +kernel) c1517tlrl_closed c1517tlrr_closed
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64418305) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517trll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trll.values = true := by
  decide +kernel
theorem c1517trlr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trlr.values = true := by
  decide +kernel
theorem c1517trl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19794466393) c1517trll c1517trlr (by decide +kernel) c1517trll_closed c1517trlr_closed
theorem c1517trrl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trrl.values = true := by
  decide +kernel
theorem c1517trrr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trrr.values = true := by
  decide +kernel
theorem c1517trr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289746298802) c1517trrl c1517trrr (by decide +kernel) c1517trrl_closed c1517trrr_closed
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289729013806) c1517trl c1517trr (by decide +kernel) c1517trl_closed c1517trr_closed
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601290189) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 10255664677
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c303200fc830ce003040fc1000c0003c00ff000fd
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 15375664677
noncomputable def c1519tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffcc0ff0c3fc03ff0c03c000c0c030000f003fc
noncomputable def c1519tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0730c103f0700c10c00730010030430c1
noncomputable def c1519tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1519tlll c1519tllr
noncomputable def c1519tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fdc03f4c0fd0c3f7303d0ff073fc10c0f400fd
noncomputable def c1519tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cb3ffd0c0c8cffdccff40ffdc3ff43ffd
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1519tlrl c1519tlrr
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1519tll c1519tlr
noncomputable def c1519trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2c3fc8cff20ffcb33f2c0fc8c3f20cfc80ff2
noncomputable def c1519trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3b03ce30f3b30cec0338c0ce0c33803ce
noncomputable def c1519trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1519trll c1519trlr
noncomputable def c1519trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00fc3fce03f3b0fce33f3b3fce
noncomputable def c1519trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1519trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1519trrl c1519trrr
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1519t⟩
theorem c1519tlll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlll.values = true := by
  decide +kernel
theorem c1519tllr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tllr.values = true := by
  decide +kernel
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1519tlll c1519tllr (by decide +kernel) c1519tlll_closed c1519tllr_closed
theorem c1519tlrl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlrl.values = true := by
  decide +kernel
theorem c1519tlrr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlrr.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1519tlrl c1519tlrr (by decide +kernel) c1519tlrl_closed c1519tlrr_closed
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trll.values = true := by
  decide +kernel
theorem c1519trlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trlr.values = true := by
  decide +kernel
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1519trll c1519trlr (by decide +kernel) c1519trll_closed c1519trlr_closed
theorem c1519trrl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trrl.values = true := by
  decide +kernel
theorem c1519trrr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trrr.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1519trrl c1519trrr (by decide +kernel) c1519trrl_closed c1519trrr_closed
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 16655664677
noncomputable def c1520tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x95bd5714000556d2010008001d6940021ef55c500097aae2d0000000320100000000600002000048c000803ae2d00001d6d201
noncomputable def c1520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17aada4a2e980003829ba60000e0800000eb692245d5bd6f35d3756f5bcd74dc001ef349171ef5bcd74dc7bd6f340448000382
noncomputable def c1520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624649337805) c1520tll c1520tlr
noncomputable def c1520trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ba6001dd7a2e9deb7aba9ba77adeaea2e9800775e8ba603deaea6e980f7aba01227bd5cb8048d6f572e012203deae8048deb7aba
noncomputable def c1520trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d375eb79d7245c03de75dd3700f79d7245d7ade75c917000099f9ba67bd5d7a2e9d6f575e9ba75bd5d79d37000099f
noncomputable def c1520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2399174350686) c1520trl c1520trr
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461601070) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6e03deb7a9ef5bd5603ac0038000), (unpackWindows 7 3 5 0x1374e2e9809174dc48b80020000), c1520t⟩
theorem c1520tll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tll.values = true := by
  decide +kernel
theorem c1520tlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlr.values = true := by
  decide +kernel
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624649337805) c1520tll c1520tlr (by decide +kernel) c1520tll_closed c1520tlr_closed
theorem c1520trl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trl.values = true := by
  decide +kernel
theorem c1520trr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trr.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2399174350686) c1520trl c1520trr (by decide +kernel) c1520trl_closed c1520trr_closed
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461601070) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 20495664677
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd00ff40ffc003040fc10ffc0003c000c030f00cfc003fc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce0c0c803f203fc83fce
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 21775664677
noncomputable def c1522tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd5b480400200075a50000000c80491a2dabbcca5e8b6aef300001d6d201246803aef3091a0000bcca5e80002f3000200eb8b400000000600002000048c0008b6ae2d297a00ebbcc
noncomputable def c1522tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x297a00075dd246875b5774002356d5c5bd2ed5ce8e40021d6d5c52468001d776f4b9d73a390122d5ce8e40489d73a398d2e004e8e6f4b8013a398d2e75ce8e634bb573a39
noncomputable def c1522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461651001) c1522tll c1522tlr
noncomputable def c1522trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbd2e75b5cb8048b56d72e012275b5cba34b800772ebd2e001dcba34b9d6d72e0000b6ada4af4b8000382000003ada4804480003822468d5b577697a356d5dd8d2e0000e08048800772e
noncomputable def c1522trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9172dab9b7a5dcb6ae6dc91700eb9b7245c000267e977000099fa5dc03ae6dc048adab6d28d2eb6adb4a34b80eb6d2bd2ed5b5cb804880eb6d2bd2e03adb4af4badab6d2
noncomputable def c1522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425504585518) c1522trl c1522trr
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2850278528477) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab69d6d5b5603ac0038000), (unpackWindows 7 3 5 0x17a5e34bd2f4246802440020000), c1522t⟩
theorem c1522tll_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tll.values = true := by
  decide +kernel
theorem c1522tlr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tlr.values = true := by
  decide +kernel
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461651001) c1522tll c1522tlr (by decide +kernel) c1522tll_closed c1522tlr_closed
theorem c1522trl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522trl.values = true := by
  decide +kernel
theorem c1522trr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522trr.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425504585518) c1522trl c1522trr (by decide +kernel) c1522trl_closed c1522trr_closed
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2850278528477) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 23055664677
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320c3c800fd00ff40ffd03ff000c1000c0003c00ff00fc1
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce0cfc80ff20ffc83fce
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 15391664677
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c304c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fccce3f3b03f3fc83f2cfcb3fdc3f43fd30c8c0e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1327664677
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6caa75bf3149588003d59ac74001d6940001d6f2010008001d69404a9d6fcc5936403aeaf000200ebabc236403aeaf0002000048c00000000602b1b0000180ac7400012300000003201
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a75be59db269d6f96725620002c7c95880eb7ea956203adfaa5588000b1f2364b7e5b59b2a80078ae0008b7e5b5800000eb79201120000e0a3a48000382012a001e2ba4d92df96d6
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566377192793) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 11 3 5 0x158e9b2a8095936446ca55892b16c9a02340020000), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566377192793) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 2607664677
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03040fc1f000400c1c030403fcc0ff0003c000c30030c00f3c3fc
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fe3c03f03f2f0fc830fec03f43032f3f04ffc1003f403f2
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 7727664677
noncomputable def c1527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc03cf03f3c00ff0033c000c0003c0c0f0333c
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03203ff43ffd0c0c803fd03f0400fd0c3f433fd
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1527tll c1527tlr
noncomputable def c1527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe0ffc8fff20c3f8f3f23c3c803f20cfc80ff2
noncomputable def c1527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3cf3cf0ff3c30cf03ff83ffe3c03cf0cf
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1527t⟩
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tll.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tlr.values = true := by
  decide +kernel
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trl.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trr.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 14127664677
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f40fc1003f4f0fdfc0f003fc000c3f030000f000c1
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffcff8f03f3c3fc33fefc0c803f20c3f8f3fe
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 15407664677
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c103f07f00100304f0c1f00f003fc000c3c030000f00ffc
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c83ffd3fff7fffdfc3f4f3fd003f7c0fd3c3f7f3fd
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe3fff8f3fefcff80ffe3c3fbf0fe3cfcbf3f20c3f833fe
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff3ff0fffcfffffc3fc33ff3c0fff03f3c3fcf3ff
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 21807664677
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd0c0c833fd0c3f403fd03ff400c103f0403fc000c0003c03ff000fd
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffc33ff0c3fcf0ff3cffc0ffe0fff803fe03fc830fe0cff8f03f
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 23087664677
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc303200fc830fe003040fc1000c0003c00ff000fd
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 14143664677
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f3f0fc00ff3f03c000c0003c3c0f030fc
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2fc3f43032fc0c800fdfcff000c103f04f0fd
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3cffbf3fe0c3fff0fefc0f830fe3c3f833fe
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 70072677
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc3203f70fd303b0c1c3f00c1c0f0030c0c003c03f0cc1
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 73272677
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fd30c83c3c30700103040fc00c003cc3f00fd
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 76472677
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc32c3f70323038cc103070c103f003000f303cc3f00fd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 79672677
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00cc3230383c303f40c1c3040fc00c003cc3f30fd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 105272677
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3c01030703c00c303000f00fc
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc32f3040fdc3f4c3e
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 111672677
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc3e03f70fd30cbc03
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 198072677
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce030403000f00fd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 201272677
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cc3200380ce030403d00c003c00040fd
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 204472677
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c800e03380fd00c003c0304032
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 1538872677
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c3030403000f00fd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 2818872677
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc32030c3c3030403d00c003c00040fd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 7938872677
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c83c30ff40c103f403c00c03300cf0c32
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 10498872677
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c83c330c80fd0ff433c00c003c0304332
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 15618872677
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0cc3d00c003c03040fd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 386872677
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83c330c8f3233c80c103f403c00c03300cf03fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 454072677
noncomputable def c1548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303c03c30f000c3030ccc03f0
noncomputable def c1548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc10c07301c3f03fccff0f01
noncomputable def c1548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1548tll c1548tlr
noncomputable def c1548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3fd30c8f3203f70fd3f0433dccf43fd
noncomputable def c1548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c33f380c33038f0e333b0c3
noncomputable def c1548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1548trl c1548trr
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1548t⟩
theorem c1548tll_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tll.values = true := by
  decide +kernel
theorem c1548tlr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tlr.values = true := by
  decide +kernel
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1548tll c1548tlr (by decide +kernel) c1548tll_closed c1548tlr_closed
theorem c1548trl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548trl.values = true := by
  decide +kernel
theorem c1548trr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548trr.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1548trl c1548trr (by decide +kernel) c1548trl_closed c1548trr_closed
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 457272677
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f003c0cf00fcc3c03f000c033003c33f0
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1cc04f01cff30010c040c1
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf2c3f43fd0cf733d03f73fd
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c33c38cce3f3b0c3
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 460472677
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0301c3f333c03f03fcc0f33f000f30f000c00f00fc033c
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4032c3f733d03f43fd3f043c1cf070c13c040c1330433d
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1550tll c1550tlr
noncomputable def c1550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303830e003b3f23fcb00e33c80f2c3cb33230c83323cc83f2
noncomputable def c1550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c3cecf3b0ce3c380ce3338fce
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trl.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trr.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 514872677
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83c30cc8f3233c80fd0ff433c00c003c0304c32
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 710072677
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3f00c1c30703c00c303000f0cfc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc0e03f70fd30c83f3
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 713272677
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f03b0fd30c83f3c3070010304cfc00c003cf3f00fd
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 716472677
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304cfc00c003cc0f3cfc
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc0ec3f703230c83f3
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 719672677
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03330cbc0e0fcc0fd03070c133f003030c003cf3f30fd
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 732472677
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0fccc320038c0e03040fd00c003c33f0032
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 745272677
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3f3c01030703c00c303000f0cfc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc32f3040fdc3f7c3e
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 758072677
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc32f0f80c100c003c33f00fd
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 764472677
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c10f040fd33f03fc00c003c03f0ffc
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 5890872677
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f70c133040fdc0f0c0100c303000f00c1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff330c80330fcc00f
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 8450872677
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f33cc8ffd30c8cf233f40c103f403c00c03300cf03fd
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 11010872677
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f33cc8c320cc8cf20ff40fd33f433c00c003c0304ffd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 18690872677
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd3307cc1c3f7c01030403c00c3030c0f30c1
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 838072677
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccccef33b3f3c3f70c103f703c00c003c0304c32
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 841272677
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f40fdc3f40c100c003cc0070c1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 844472677
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33b00e33383f300c80fdc3f40c100c003cc304c32
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 2178872677
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fcc3f3cfcfff3c3f70c103f703c00c003c0304c32
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 3458872677
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f40fdc3f40c100c003cc0070c1
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cff3f3cc3f3cfcfff3
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 16258872677
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc320fcfc3d00c003c03040fd
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 1030072677
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc1cff30fc0ff00c1c0f0ff000f03f000c3030cfc00fc
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fccfce3038cce0fcc3fdcff40fdcf04fc1c3f4c32
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 1033272677
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073fcc0070c1c3f003c03f33f000c03f03fc03fc
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf33338fce0fcf3fd30cb0fdc0f40fd0ff4c0e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 1036472677
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303c03f0ff000c03f0cfc003c
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f73c13f04cc1cff00c1c3043c1
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec03b0320ff73fd00c8c32
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1094072677
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c1cff00c1c3040fcc3f003c00c3030c0f03fc
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff33338fce0fcf3fd30cb0fd3f040fd0ff4c0e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1097272677
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f043fccff00fc00c003cc3f3001
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff33f38cf30fccc3230383fd03f70fdcff4cce
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 1100472677
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f73c133043c13f040c10ff33fc03f003000f303cc3f30c1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 1158072677
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdcf04fc133040c1c3043c10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff33f383cecf383f3303b3f23fc8c320ff73fd0fc8cce
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 1161272677
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdc0f40fdcf070c10f04fc1c0043fccff00fc00c003cc3f00c1
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cf3ce3f383f33338ff230383f2cff4c32cfc83ce
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1164472677
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fccff00fc00c003cc0f30fc
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff4fc133043c1cf040fd
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec03b3f2c0c8c320fc8ff2
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1033312677
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0cec338c32cf04fc10034c0e
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 1033352677
noncomputable def c1580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003c0cf00fcc3c0cf000c033003c03f0
noncomputable def c1580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fc1003700dc3043c1c00730103073c1
noncomputable def c1580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1580tll c1580tlr
noncomputable def c1580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0338cf23fc8c0ecf34c3203370cd0f34f32
noncomputable def c1580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3333f3803333383cecf3b033
noncomputable def c1580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1580trl c1580trr
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1580t⟩
theorem c1580tll_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tll.values = true := by
  decide +kernel
theorem c1580tlr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tlr.values = true := by
  decide +kernel
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1580tll c1580tlr (by decide +kernel) c1580tll_closed c1580tlr_closed
theorem c1580trl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trl.values = true := by
  decide +kernel
theorem c1580trr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trr.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1580trl c1580trr (by decide +kernel) c1580trl_closed c1580trr_closed
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 393432677
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf433c00c033000f00c1
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3ce030cff230c8f3233c80ce
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 457432677
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec3380c300f4c320f073c13f04c0e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 1033432677
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf73c13f070c1c0040c10f043fc03f30fc3fc00300fc33f000f33fc
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3ccfce03cccf3c338c0e033b3fdc3f43fd30c8cce
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 1097432677
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070fc00c003c03f3001
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf0ce03ccc0e3f0403d30c80ce
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 14095728677
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ccccc0003c0c0f00330000c03030cc0c03330
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cc10ccf3333c0030400cd
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33800ce0c3383cf23c0c830f23c3c8fcf2
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fcc03f0cf3b33ce000fc00ff
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 20559680677
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070fc030403c00c00f0c3c00fc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cec00cc0ecf04fc130c80ce
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 20623680677
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0001030403c00c00f0c3c00fc
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cec00cc0ecf04fc130c80ce
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 20751680677
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3f00c1c30403c00c00f0c3c00fc
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003c00c0ce3f04c32303b0ce
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 20943680677
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33b0033f04c3233043c1cf04c0e
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 21007680677
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc3230380ce03f00c100c00f000f03c1
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 21071680677
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f30380cec00c0c10f0403c00c00f003f0c32
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 21263680677
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33b0333f04c3233043c1cf04c0e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 21327680677
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070fc030403c00c00f0c3c00fc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cec0ccc0ecf04fc130c80ce
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 21391680677
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c100f00fc00c00f0c3c30fc
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0ccc33f0cc0ceff04c32303b0ce
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 21583680677
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc030403c00c00f0c3c303c
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0cec0ccc320f073c13f04c0e
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 24719680677
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc833c00c033000f00c1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c303383ce030c03f
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 24783680677
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301c3f0c01cc0403cc0f00f000c3030c3c00fc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03fc33b003030cc32303b3c133043c13f040ce
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 25359680677
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc00f30033830ce0c3cc00c103f04003c000c003f000ff03032
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 25423680677
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133040fc00c003cc0f30fc
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cc0f3c3cc0ce3f04c32303b0ce
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 153312677
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce000cc320f0400d30380010c0403c00c00f003f00c1
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 281312677
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380030034c323038301030403c00c00f003f03c1
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 793312677
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c3f0c010c0403cc0f00f000c3030c3c00fc
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33803330c8c0e0338fc100343c1c304cc1cf0700d
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 921312677
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc330338c3230380330f04301030403c00c00f003f000d
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 281352677
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380030034c323038301030403c00c00f003f03c1
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 793352677
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc307f010307301f0043013c070fcc0f00fcc3c0030c0c00f000f0c01
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c338c0e0338033c037fc100373c1f3043c13f04c32
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 921352677
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc330338c3230380330f04301030403c00c00f003f000d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 153392677
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc0e033b0ce00f703d0f073c13f04c32
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 281392677
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c0cec338003c0f4c32cf04fc100f4c0e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 793392677
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1cc07c010c04f0103f003cc0f00f000c3030c3c30fc
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30ccc0ec0f4c320338fc1ff043c13307cc1cf0403d
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 921392677
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc0e00f4c320338301030403c00c00f003f03c1
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 729432677
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf433d03043fc0c043c13cf0c3c0cf03f000c00f000f00fc
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380f33338f0e03383ceffcbcf23fcbf32f0c8f3233c8c0e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 159680677
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x338303030403000f0c32
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 2847680677
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030c0c100c003c0004c32
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 15647680677
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30703c00c303000f0c01
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303033b0ce0c0cf03
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 415680677
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0c0ccf23fc80ce0304c3200c003c0cf0f32
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 479680677
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0cff23cc8cf20338001030403c00c03300cf0c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 735696677
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc0cd0f34c3200040c100c0cf000f000d
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 735728677
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303383ce33c8c323cc8ff2030403c0cf0cf000c03303fc03cd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 735776677
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf307c3d03070c1330403cc0f0cf000c3030f3c3c01
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33c338333cccfffd30cb3fdf3f43fd3ff40ce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 799680677
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc0cec33b333f3070c1330703c00c003c0304c32
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 3487680677
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33033b0c130cb00100c003c03070ce
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 8607680677
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf23fcbf32f0c8f3233c8f3c0304c3c00c003c0cf0c32
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3c33333cc3ce0338cce3f38ff3
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 16287680677
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333033b0ce0cccf33
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 21407680677
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc333f0380ce33ccc3203043c103f003003c003c33f0c0e
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 16415680677
noncomputable def c1625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fc000f0c03c003f00cf0000c0c030303c0ccf0
noncomputable def c1625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c3043301333f03001cc0073301
noncomputable def c1625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1625tll c1625tlr
noncomputable def c1625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3b300e0cc3b30320cf0733c10c0c8300e
noncomputable def c1625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fcc03f030ff33333033803330cccc003f
noncomputable def c1625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1625trl c1625trr
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1625t⟩
theorem c1625tll_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tll.values = true := by
  decide +kernel
theorem c1625tlr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tlr.values = true := by
  decide +kernel
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1625tll c1625tlr (by decide +kernel) c1625tll_closed c1625tlr_closed
theorem c1625trl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625trl.values = true := by
  decide +kernel
theorem c1625trr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625trr.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1625trl c1625trr (by decide +kernel) c1625trl_closed c1625trr_closed
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 1119680677
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccccf23fc80ce0304c3200c003c0cf0f32
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 553312677
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c80fe030403000f0c0d
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 20521352677
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0400c13c307ccfcf03f00cfc3c007c03c3f3c0003c3c3c00030f00c000f0033c000fc
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cffc03f03cffc0fecfcf800fe000ff303ecc0c8303eccf34300dcc03433cd0c0c83f3e
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 7721432677
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf433c00c033000f00c1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033cff230c8f3233c80fe
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 9001432677
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1cc07c010c04f0103f003cc0f00f000c3030c3c30fc
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c0fe30c8c3ec3f8fc1ff043c13307cc1cf04c3d
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 20521432677
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fc00fe3c0f430320c3f800c103f04003c000c003f000ff0303d
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 21801432677
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0fec3f80ff30f4c32cf04fc1ff04c3e
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 4015680677
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc03303c3fe03fb0fecff8cf2c0c8c32030403000f3001c30703e
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 4655680677
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf23307cc1c0cbc01030403c00c3030c0f30c1
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe30ccc0f0ffb3fec0f80fec3f8ffe
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 12591680677
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fc33003c0fe30fbc3e00cc3c1f3f00c103f003003c003c33f0c32
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 14127728677
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320304ccdf33433c3cf003c00c3c30f0f3f3c
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30ffc3ff3f83fef3c80fe33f8ffe
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
