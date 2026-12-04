import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c212M : Machine 4 := unpackMachine4 75432477
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 78632477
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303033403200380cc03040f000c0c3000303c1
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 85032477
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 88232477
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x383030f040cd00c80cc00040f000c0c3000300c1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 91432477
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 94632477
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303033403200380cc03040f000c0c3000303c1
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 101032477
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 104232477
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01030700c03330cc03c30f000c303030c000c
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c03200f83033f040cd33043c1cf070cd
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 110632477
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30700c03330cc03c30f000c303030c000c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c03e300c30303370cd0f073c13f04032
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 117032477
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 120232477
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 123432477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f040ccc3300c1c3c000c00c0c3003c0c0c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0f200f830300cb0323f040cdc3340f2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 126632477
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c3033403200f80cc03040f000c0c3000303c1
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 129832477
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030334032003003030c00c1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 193832477
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30303c8032c0cb0f203340c1c30400c00c0c3030330cd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1537832477
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8303030c0c100c0c3000300cd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2817832477
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320c0c0c300040c100c0c3000300cd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 4097832477
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8303030c0c100c0c3000300cd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 7937832477
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8303030c0c100c0c3000300cd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 9217832477
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320c0c0c300040c100c0c3000300cd
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 14337832477
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c8303030c0c100c0c3000300cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15617832477
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30400c00c303030c300c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c3340320c0cf03
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 16897832477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf337c0c0307c3000c0c3000330c1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c30333cbcf2cc0c0c3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22017832477
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c8303030c0c100c0c3000300cd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 23297832477
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc334c0c00c0c3000300c1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f30303cb0f20c0cf03
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 385832477
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff00003030f00f3c033f00f0c03330000c03030030c03f30
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30303c0c0c3200cc80f3200f340fcd0030400cd033340032
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 449832477
noncomputable def c238tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x621e01c26a1e87800040c001801c26a0002000040c0000000060088380001807a0e0000601887800040c
noncomputable def c238tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x621e01c1131e87c2709a8001801c113000642709a8001905426a1887c1509a87a1f05426a1887c2709a8
noncomputable def c238tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097957767592) c238tlll c238tllr
noncomputable def c238tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3829845e87c27044c0000000c804006427044c00190541131887c15044c7a1f0541131887c27044c
noncomputable def c238tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43d0382a0f40004e136310310382a0f40000e1363143d0000e0740002a0a631000138298c40002a13631
noncomputable def c238tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18253625373) c238tlrl c238tlrr
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097957766220) c238tll c238tlr
noncomputable def c238trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x311384e0f40c42a1383d43d0a84e0f40c40e1383d43d0a82a0f40c44e0a83d43d1382a0f50f40e1383d
noncomputable def c238trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43d0a829f090f40e0a7c20310a829f090f400037c201100000e090f400003820310000df080c40e0a7c2
noncomputable def c238trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165091747901) c238trll c238trlr
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7a1f09c148c0064270523621f09c148d887c1505237a1e01c148c00641505237a1f054148c00200705230311384df090f44e137c20310a84df090f44e0a7c20310384df090f40e137c243d0a84df098878070523
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52695181250) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52657432637) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1384d5098e1384e105400384e0a541438280018000), (unpackWindows 8 3 5 0x7a1ec43c00621e8031002200020000), c238t⟩
theorem c238tlll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlll.values = true := by
  decide +kernel
theorem c238tllr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tllr.values = true := by
  decide +kernel
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097957767592) c238tlll c238tllr (by decide +kernel) c238tlll_closed c238tllr_closed
theorem c238tlrl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlrl.values = true := by
  decide +kernel
theorem c238tlrr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlrr.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18253625373) c238tlrl c238tlrr (by decide +kernel) c238tlrl_closed c238tlrr_closed
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097957766220) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trll.values = true := by
  decide +kernel
theorem c238trlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trlr.values = true := by
  decide +kernel
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165091747901) c238trll c238trlr (by decide +kernel) c238trll_closed c238trlr_closed
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52695181250) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52657432637) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 769832477
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf3300c80cdc33433333040c1c30400c00c0c30c033cc1
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 833832477
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfcf2c0c8cf20ccf0cdc3040cdf03003030c000c0304032
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2177832477
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330400c00c303030c300c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333c3340320cccf33
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 3457832477
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3040cdc00403030c000c0304032
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 4737832477
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccc03203370cd030403030c000cc307032
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8577832477
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0c00c0c300033c0c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c0c8333cccff33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 9857832477
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0f00c833333cc0c1303400c00c0c3000040cd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 16257832477
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1003300c00c303030c3c01
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333c3340320cccf33
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 17537832477
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf337c0c0307c3000c0c3000330c1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc33333cbcf2cccccf3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22657832477
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03040cc1ccc30c30c0cc3000c100c30300ccc0333030000c0303000033030c
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccdc3334f0cd03334cccd0c33700cd303373cc1333043cc10033730cd
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccc30f330ccc0333c0ccc3333c33c8c0f2033c800f2000c8c032c03c8ccf2
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc333fc0cfcc33fcccfcf03ffc0ff3cf33c3cc3cf33f3cc033f
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30ccc00), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1029032477
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3030cf00fc0ff03cc00f000c0c300cc30f0
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04fcc03070c133303cc3c300ccc3333cc
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1032232477
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000c0fc0ff030300f0c3c033000c0c303cc0cf0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04fcc00043ccc330ccccf30301
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3cd00cb0cd0c340cd0f37032
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf3300cf0330ccf0ce0f3b30ec03830e033b3ce
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1035432477
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c30ff00030c0c03c30f000c0c303cc0cf0
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1cf30fccc330ccc0f300c1
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb032c3343cdcf34332
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3ce0ccf333033b0cec03830ecc383ce
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1045032477
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc3c0cf03fc33303cc0c3000c30300cc00f0
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf30fcc03070cc3330f0c0c3330c03303cc
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8332ccc83cdcf340cdcf04fc1c334032
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf330f3b3ce0ccf30e033b00ecfc800e0c3b0ce
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1048232477
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83cdcf3703203373c13f04cc103070c10f070cd
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33cf3b0ce0f38333cc3b00e0c3b3f2c3c83f200380ce
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1051432477
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc000e00c380032003340ccd030c800c1003300ccc033c000300c0c033300003003c1
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1054632477
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cc0030c0c0c330f033c0f3000c0c3003c0ff0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3343c1cf04fc13f300c133303cccf330c1
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b0f20fcb3f20ccb332cf34032c0c80f2
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330f3b3cecc380cec338033
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1061032477
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c30ff00030c0c03c30f000c0c303cc0cf0
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1cf30fccc330ccc0f300c1
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb032c3343cdcf34332
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3fe0ccf33303fb0fec0f833eccf83fe
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1064232477
noncomputable def c257tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0c33c0ccf00f3c33030000c0c0300c0c00cf0
noncomputable def c257tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cccc30cf0c0fc30c30c30030300ccc030330c
noncomputable def c257tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c257tlll c257tllr
noncomputable def c257tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccc3330cccc0f33330ccc0330c0cc0c3300ccc
noncomputable def c257tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf043cc1cf30430c1cc00400c1c030730c1
noncomputable def c257tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c257tlrl c257tlrr
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c257tll c257tlr
noncomputable def c257trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd3033403cdc0f3400cd30f0433c1ccf0700cd
noncomputable def c257trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8ccf2c0fc8c0f2c00c8c032c03cb0cf2
noncomputable def c257trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c257trll c257trlr
noncomputable def c257trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303cfb0f3e33cfb033ec00f8c03e00cf8c33e
noncomputable def c257trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccc0f3330ccc3333ccccf0f33
noncomputable def c257trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c257trrl c257trrr
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c257t⟩
theorem c257tlll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlll.values = true := by
  decide +kernel
theorem c257tllr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tllr.values = true := by
  decide +kernel
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c257tlll c257tllr (by decide +kernel) c257tlll_closed c257tllr_closed
theorem c257tlrl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlrl.values = true := by
  decide +kernel
theorem c257tlrr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlrr.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c257tlrl c257tlrr (by decide +kernel) c257tlrl_closed c257tlrr_closed
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trll.values = true := by
  decide +kernel
theorem c257trlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trlr.values = true := by
  decide +kernel
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c257trll c257trlr (by decide +kernel) c257trll_closed c257trlr_closed
theorem c257trrl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trrl.values = true := by
  decide +kernel
theorem c257trrr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trrr.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c257trrl c257trrr (by decide +kernel) c257trrl_closed c257trrr_closed
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1067432477
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc804000496d2010008392d0d088a8e4b83cac2a392e0f1157800040c855e0001031e838000180000000006008838000180000800010300000e4b690
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x115780725a3855e01c968c88a80037caac2a000df2800200725a3011001caab91580072aaeabd0000e4740440000382abd00000e0a1580072aae
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18253625629) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe4392c0018000), (unpackWindows 10 3 5 0x2b0a911585608ac2157a2afabd002200020000), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18253625629) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1077032477
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04fcc03070c133303cc3c300ccc3333cc
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1080232477
noncomputable def c260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c003300c30330f033c0f3000c0c3003c0ff0
noncomputable def c260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10f333cc03330cc3330fcc
noncomputable def c260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c260tll c260tlr
noncomputable def c260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c260trl c260trr
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tll_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tll.values = true := by
  decide +kernel
theorem c260tlr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tlr.values = true := by
  decide +kernel
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c260tll c260tlr (by decide +kernel) c260tll_closed c260tlr_closed
theorem c260trl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trl.values = true := by
  decide +kernel
theorem c260trr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trr.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c260trl c260trr (by decide +kernel) c260trl_closed c260trr_closed
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1083432477
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c103333330c00330cccccc030000c0c0333030000c03030033c0330c
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccf033e000f8033e00cccc0f2033c8c032303340032003c8ccf2
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1086632477
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0f073c13f04fcc03043ccc330ccccf330c1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccf803e0fcb3f2c0fb33203cb032cf340320ccb0f2
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf3333ccf3fec3f83fe0ccc0f3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1089832477
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330400cd0cc33330c00304300ccc0333030000c0303000030030c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc0cf2333c80333300c800f203334cccd000c8c0f2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1157032477
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3043c1cf043cc3f300cc3c33f0c33300c1
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800e33cbcf20fcb33203cb032cf340320ccb0f2
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33cf38333ccccccef3380ce0c3b30ec3383ce
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1160232477
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3c33f0cf03000c303030c0fc00f033c033000c0c303cc0ff0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0c3400dc03730d0f040c1c3040010f30fcc0c073c1
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03830ecfcbcf20fc800ec3cb33203cb032cf340320cc8cf2
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cc3cecf38cce033b0cef33b033
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1163432477
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030c33c0ff000c0c303cc000c
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34032c3040cd3330fcc03070cd
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3b3f2003b00e33cbcf2ccc80f2c3c83f2
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3383ce033b0ce333b3ce
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1173032477
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040cc10cc33300c00c33330c000303330cccc33030000c0303000cc0300c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf333333338ccf2033380333303c8c032003c8cccd303340ccd000c80cf2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1176232477
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ce70e8d464045c3a351900088074d3473943a373601150e8dcd800080001031c89800040c0000000060088380001809a0e00006023a9800040c
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739c3a714875340003a1d739d46d94862e751b65210000000c8040440003a1d8b9c01d1191ce50074cf08b9401d33c11340003a1d
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986154415204) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44d00000e081170e99729002346d95a40440000382002346e5ca5ce70e99729045c3a71485ce751b97298b9d46e5ca62e70e99729
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ea601d1a8c11d00039d2000801d1a8dc8980746a373903a36d3811d0e8db4e00003a36249ce40074e368b9001d38d9ce400039d2
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3656090911618) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2398486119713) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a340018000), (unpackWindows 13 3 5 0x23a8ea6e44c008822e8b9ce73b5342268739002200020000), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986154415204) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3656090911618) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2398486119713) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1182632477
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337330c0030400cd00033300c000c03030cc0c0330c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333333333803330ccccccf2300c8c0f2033c80cce
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1189032477
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030c33c0ff000c0c303cc000c
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3343cdcf370c13330fcc03040cd
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ef3c83f2cfcb0f20ccb33203c8cf2
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfcfe03fb0fe33fb3fe
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1195432477
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x307f00c0cc30000c000c03030cc0c3300c
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c8c0f23c3c8c03230337c0cd000cbc032
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c271tll c271tlr
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccc03333f3fbfcfe0cccc3cfe333fbccfefccf8333ecccf8f33e033fb3cfe
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1205032477
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0000c03fc033f0ccfc03ff0cf3c330f00f3c33030000c030300c3c003f0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003373fccccf300fcc0030730cccf3303f0c0cc33330ccfc3003cc
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf8cf3e33fc8ccf230fc8c03e303c80032300c80fcd00f34c3cd33f340cf2
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf333300ccc333303cccc3fe03ff8ccfe303f80cfe00ff8cffe
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1208232477
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x52943936d51f88800040c001e01cb0d0002000040c0000000060088380001808a0e0000601568800040c
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a9526d5567114000391d529526d5564044000391d529401cadb1ea50072b6c0000000c806d14000391d
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65781685076) c273tll c273tlr
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7e2201c9a8c00200726a355a201c9a8d4ab00038ca52ac3936b180fc0e4dac603f0000e3294ab0072db6c4500000e080000e4d79201100000e09ea50e5b55903d4396d564007c9b5561b4500000e09eab0072db6
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418696439129) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 13 3 5 0x1f852acfc45568800f03d4f5294a56228b45002200020000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65781685076) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418696439129) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1211432477
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030c33c0ff000c0c303cc000c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0cd0f373cd03070c1f330fccff300cd
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303eccfb3f23fcbff233cbcf2ccc80f2c3c83f2
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfffe0ccf3330ffb3fec3f8cfef3f8ffe
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1214632477
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c8c032303c8c0cd0030400cd000c833cc0cc33330c0003000300c0c33030cc0303fcc
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcc0ff30ffcc33f3ccccc03f3ccfcc033303ff8cffe333f80ff2303f80cfe30ff83333
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 23070664477
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0c00c0c300033c0c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00fccf2c0c80f2c3cbcf2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 7742664477
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f40cc1003f7330c00c30330c00304300ccccc0000c00cc000300c0c330300ccc3300c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfcccfb303e0ccf800cf333c8c0f2033c8c032333f40032003c8303e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 23064272477
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338c3f00c83c103f400e0c040cc00040f000c0c3000300c1
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 24449872477
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c83c330fc0c100c0c3000300fd
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 25089872477
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfd3ff40c100c0c3000300fd
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1294688477
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 2574688477
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x338000f03f0400fd000c803cc0000403f0000c030300003000c1
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 3854688477
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 7694688477
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 8974688477
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x338000f03f0400fd000c803cc0000403f0000c030300003000c1
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 10254688477
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 14094688477
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce000fc0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 15374688477
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30010030703cc3003003cc30f3303f030fc03030000c0c03000fc0000c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0338003f000cb0032003383fc1003f70fc10c3040fc133f0700fd
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 16654688477
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x338003f000c800fd0c3f4303200304000c00f30f030000c0303000fc00fc1
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 21774688477
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce000fc0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 23054688477
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c01cd0d00074db3434722b36cecb1c8a8073b2cadaa01cecb2b6acdb3b2c722a0002cb000200736a0001d36cda82b63800018000000000600883800018000080001032b6a8000b2c
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d5b0e6d9d50390d9b67540e40e6d9d5b56c000e674000366d739456c39b67540000e6d7110110000e676b6acdb36d8adaa01cdb61c8acdb36d80000000c80515b000399d
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961324132056) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb56cd9aeb080e4000384e0390d9aeb0915b0e6bac2b56c39aeb0915b366bac2b56c002eb080e4000bac2456c002eb0915b0000382b56cd9b67540440000382b56c0000e080e40e6bac2
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c884db35b7ada136cd6ddc8800735b77220000163eb68000058fada001cd6dc0e4366d84e456cd9b613915b0e6d84eb56c000e1380e40e6d84eb56c39b613ad5b366d84e
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192658745422) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192715803093) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 9 3 5 0x5ab6456d5b55c8a800e039002200020000), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961324132056) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192658745422) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192715803093) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 542688477
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff03033f3033c3c3000c0c303cc03f0
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04fcc03043ccc330ccccf330c1
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800e03cb0f20fc8c320cc80320ff73fdc0cb332
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c00cc030c0c3cecf380ce0c3b30ec338003
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 606688477
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30403cc03f30000c03fc03ff00303003f00c3c03cf00ccc000300c0c03c300fcc033f0
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c0c0300c0c0fce0333803ce0000c0f32030c8033203ff400fd033f403fd000c800ce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1182688477
noncomputable def c294tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f300ccc333300fcc03c30000c03030cc0c33c30
noncomputable def c294tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc003f0cc3c03cf0cf3c033f0
noncomputable def c294tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c294tlll c294tllr
noncomputable def c294tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0fc333f0ccc330330ccc0300c0ccf033330c
noncomputable def c294tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd003f4c0fd033f400c1ccf300fcccff300fc1
noncomputable def c294tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c294tlrl c294tlrr
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c294tll c294tlr
noncomputable def c294trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332030c8cc3200cc8003230ff40ffd33ff4c032
noncomputable def c294trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e33fc8c00e33038ccf233cc8c0f2033c8c3f2
noncomputable def c294trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c294trll c294trlr
noncomputable def c294trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303330f380fce33f38ccce00338c0ce0333803ce
noncomputable def c294trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc33330f0cf3c3300ccf3333
noncomputable def c294trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c294trrl c294trrr
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c294t⟩
theorem c294tlll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlll.values = true := by
  decide +kernel
theorem c294tllr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tllr.values = true := by
  decide +kernel
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c294tlll c294tllr (by decide +kernel) c294tlll_closed c294tllr_closed
theorem c294tlrl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlrl.values = true := by
  decide +kernel
theorem c294tlrr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlrr.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c294tlrl c294tlrr (by decide +kernel) c294tlrl_closed c294tlrr_closed
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trll.values = true := by
  decide +kernel
theorem c294trlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trlr.values = true := by
  decide +kernel
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c294trll c294trlr (by decide +kernel) c294trll_closed c294trlr_closed
theorem c294trrl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trrl.values = true := by
  decide +kernel
theorem c294trrr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trrr.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c294trrl c294trrr (by decide +kernel) c294trrl_closed c294trrr_closed
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1246688477
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd03f3000c103f04000c000c0303000fc003cc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303ccc0cf300fcc0fce003380cce00f380333
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1326688477
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3000c13003003ccc0f3303f030fc03030000c0c03000fc0000c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8300f000cb0032003f83fc1003f70fc10c3040fc133f0700fd
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2606688477
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f30c001c003003ccc0f3303f030fc03030000c3003000fc0000c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8300fc03f40032003f8cfc10ff040fc1c0304c0c1c3f0400fd
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087
