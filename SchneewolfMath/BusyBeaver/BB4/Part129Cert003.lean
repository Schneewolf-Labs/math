import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c489M : Machine 4 := unpackMachine4 291819297
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c080f0200c0800fdc03f70302c0f0700c100f04300c000c0303000304c3c1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300033000f00fe000f800fe0000c03c2c0f0800c233c083f02c0308c3c2
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 419819297
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3000c03c203c0800c2000f803c1003f4300c000c03030003040302
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 483819297
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f8c00300f080f0200308003e003f400c100f04300c000c030300c0040302
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 547819297
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3023000830020000800fdc03f70002c0f0700c100f04300c000c0303000304c3c1
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8c003000fb03c230f0800fec03083f020030b0f0230c080f0233c0803c2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 867819297
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3023000b30020000800fdc03f70002c0f0700c100f04300c000c0303000304c3c1
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033003fb00fe30f0803c2c0f08003e003083f02cfc0b0f0230c080f0233c0b00c2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 931819297
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cf30333c0cc00fe00f08003e300cc0f02003f403020030400300c0c0300c00f0400c2
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 163819497
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf002c000bc002c03f7c3c1003f4000200f0400c1c0304303c000c03030f000703c1
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf003003fb00fef0f0803c2c0f08003e0030bcf023fc080f02c0c0bc302c3c0b00c2
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 227819497
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000803020000800fdc03f70002c0f0700c100f04303c000c0303000307c3c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8f003000fb03c2f0f0800fec0308ff020030b0f02f0c080f02f3c0803c2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 291819497
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c080f0200c0800fdc03f70302c0f0700c100f04303c000c0303000307c3c1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000cf0030000c00fec03fb0003f0f0803c2c0f0800c2f3c08ff02c0308003e
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 419819497
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c00c03c203c0800c2000f803c1003f4303c000c03030003040302
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 483819497
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f8f00300f080f0200308003e003f403c10c0f4303c000c03030003040302
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 867819497
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x302f000bf0020000800fdc03f70002c0f0700c100f04303c000c0303000307c3c1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033003fb00fef0f0803c2c0f08003e00308ff02ffc0b0f02f0c080f02f3c0b00c2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 931819497
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000f800c200f0800fe00c0803c1003f4303c000c03030003040f02
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1187819497
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3020030403c1003f4f03c000c030300c0f3f03c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333c3fbf0fe3c0cc00fe0030803c2000f830fe
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 99827297
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 163827297
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c080fdc3f400200040c100c0c3030330c1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03e03fb0fe0f0b3c23c080c2c308fc2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 227827297
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fd000830203070c100c0c3030300fd
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 291827297
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303fb0fe000cfc2c3083c2cf0803e
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 419827297
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0c20f0803e03040fd00c0c303030302
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 483827297
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00303083c200f80c103f4c0c00c0c303004302
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 547827297
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c0b0fd000b00203070c100c0c3030300fd
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03e03fb0fe0f0b3c23c080c2c308fc2
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 739827297
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3fb3c2030b0c20f08fc2
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 803827297
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080fdc3f430230040c100c0c3030330c1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf03e03fb0fecf08fc2030b0c20f0803e
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 867827297
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c0b0fd000b00203070c100c0c3030300fd
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03e03fb0fe0f0b3c23c080c2c308fc2
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 931827297
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fec3fb0333f0bfc2c3083c2cf0803e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1187827297
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf03e03fb0fecf08fc2c308cc20f0803e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 163827497
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0b002c3f400230080c1c304c3c00c0c30c0040fd
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fbc03ff0803e03f83c2cf080c23c0bf02c308fc2
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 227827497
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0fd000b00203070c100c0c3030f00fd
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef00ffc200f80fe0f0b3c2fc080c2c308fc2
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 291827497
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0b0fd0c0b30203070c100c0c3030f00fd
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00c0fec3f80033f0bfc2c3083c2cf0803e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 419827497
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef00c0c20f0803e03040fd00c0c3030f0302
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 483827497
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc0303083c200f8c3d03f4c3c00c0c300304302
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 867827497
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002f00b0c103f4c3c00c0c3003070fd
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef0cffc200f80fe0f0b3c2fc080c2c308fc2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 931827497
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0cc0c20f0803e03040fd00c0c3030f0302
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1187827497
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303f83c200f8cfe0c080c103f4c3c00c0c30f0f00c2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 99835237
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c302030803e03300c100c0c3000300fd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 99835257
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303080020c0803e00f4001030400c00c0c3003300fd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 99835277
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c080c200f80c100c0c3003300fd
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 99835597
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c080c200f80c100c0c3003f00fd
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 163835217
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c200f80fd00c0c300304302
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 227835237
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304cc103f4fcc33303cccf300c1
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3083c2cf08f02cff4302cc080c2
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 227835257
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080fdc3f4002c0040c100c0c3030330c1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fe0f0f3c3c30803ecc08f0203080fe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 227835277
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0fd000b00203070c100c0c3030300fd
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c3f83c3cf0c03e3c080c2c3080fe
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 227835297
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fd000830203070c100c0c3030300fd
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c00c3c3cf0c0fe030b0c200fb0fe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 227835477
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0fd000b00203070c100c0c3030f00fd
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3c30803e3c0bf0203080fe
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 227835497
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0fd000b00203070c100c0c3030f00fd
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc030f0f3c300f80fefc080c2c30b0fe
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 2851835217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf030c0c200f83c3000803d03f400100c0c300304302
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4131835217
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e0f0c0fd00c0c300304302
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5411835217
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e000c3c303f430200c0c3003040c2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 7971835217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f403fd0ffc000c10330430f00f3c00330000c0303003cc033f0
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03f0c00cf0333c033e03cf80cc200c0800c2000f803c3
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 9251835217
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30033c030200308003e0030400fd000c0303000c040c02
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 10531835217
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e0f0c0fd00c0c300304302
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 11811835217
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c3000c3030f0c30203080c100c0c3003f403e
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 15651835217
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0c200f83c330f40fd00c0c300304302
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 18211835217
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308302cc08f02c3040fd00c0c3003070fd
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc3ff0cc3ff00c3c300f8003c00f3c3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 24611835217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030803e0f0c0fd00c0c300304302
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 419835217
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c0f3e00f0c0cc200c0800c2000f800fd003040cc10cfc000300c0c00f300ffc00ffd
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 483835237
noncomputable def c545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0c003300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1cf30ccc0f300cccc30f0cc330fcc
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c545tll c545tlr
noncomputable def c545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2cc08f023008002c0083020ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c303f833eccf803e0f0b3c2c0f83fe
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tll.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tlr.values = true := by
  decide +kernel
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trl.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trr.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 483835257
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30010c04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff733d03f70fdcf0703d3c040c1c30433d
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c20c0b302000b0023008f02
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c30ff80c3c0f833e03fb0c3
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 483835277
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0083fdcff4002ccf40fd03070c10cf70fd
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3c200fb03e030b0c20c0b3023c083c2
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 483835297
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c00fe3000c03c203c0800c2000f80c020030400fd0c00400300c0c0300c03c040302
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 483835477
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e9300003020198000eab4c630000302498c0000c08000000320100000000600cc58000180659e00012300000eb2819
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc01d64cc0660075b4a332c000df58003000361200000190c080005650302019800016380030eb2642
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089289446146) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac80018000), (unpackWindows 9 3 5 0x1996659e0332cf4bd26498c63180030000), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089289446146) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 547835237
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c13304fcc33303cccf300c1
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080c2c30b3020ff73fd0c08f02
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe00f833eccf83fe
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 547835257
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004ccc3f30ff000c0c3033c0c0c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd000b0fdc30703d03f43fd
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c551tll c551tlr
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3feccf80fe330c03e0f0b3c20308302cc08f02c30833e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 547835277
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08002c0083fd03f70fdcff40c13330fcc3fc003030c0cf030330c1
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3fe03fb0fecff833e00fb03e0f08f02030b0c2cf0b33e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 547835297
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf02c0c08c3020c00b0002300080302c03f700c1003f4300c000c03030003040002
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0cc3c33000c00fec03f803c330f0803c2c0f0800c233c083f02c0308003e
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 547835477
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0bc3023c00b0002f00080302c03f700c1003f4303c000c03030003040002
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0fc3c3c03f8003e003f803c3c0f0b00c200f08ff02c3c0bcf020030bc3c2
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 611835217
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff400c1003f40cfd0fcc033f0000c030300f0c03ff0
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0c0303c0c03c3030f80f3e003080cc2000f80003
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 739835237
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0c23c0bf02030803e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 739835257
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c02c3f703d03f40020307cccc007c0c00c0c3033330c1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc0c2c308f020c0b302fc0803e
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 739835277
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080fdc3f4302f3300c100c0c3033330c1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03efc080c2c30b03e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 3363835217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c200f83f303f4cfd00c0c300304302
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 5923835217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcc03e00cc00f0c080fd33f4c0100c0c3003040c2
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 8483835217
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfd0cff40cc1003f430fd0cfc03ff0000c0303003cc000c1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03f303fcc03cf03308003e0fff40302003080f3e
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 12323835217
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff43fc1003f430fd0ffc000c1000c030300cfc033c1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03f303fcc03cf000f80f3e0fff40302003080f33
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 16163835217
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0c200f83f303f4cfd00c0c300304302
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 18723835217
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308cfdf3f4302f0040c100c0c30f0c00fd
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f30fbc3ef0cccff
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 25123835217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff00fcc00c2000f80ff30fff430fd0cff400c1000c03030003f40302
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 867835257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c3f4002c0080c1c307c0c00c0c30c0040fd
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3f83f3cfcf0c200fbf02cc08f020308cfe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 867835277
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0fd000b00203070c100c0c30f0300fd
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cfefc080c2c30bcfe
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 867835297
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002300b0c103f7c0c00c0c3003070fd
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0330fcf3f300f8cfefc080c2c30bcfe
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 867835337
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f30c080c200fbc0c030400c00c0c3030300fd
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 867835477
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0fd000b00203070c100c0c30f0f00fd
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcfe0fcf3f3c30803e3c0bf020308cfe
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 867835497
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002f00b0c103f7c3c00c0c3003070fd
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc330fcf3f300f8cfefc080c2c30bcfe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 867835537
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc0fe33f83fe03083c20f040fd0c0803e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 867835577
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0c200f8cfe03040fd00c0c30f0f0302
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3491835217
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b3023008002c00bc0203f70c1c0f700100c0c3003070fd
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff3cfccff3f03ccf3f3cf0c2fc080c200f83f3
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 4771835217
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c3040fd00c0c3003070fd
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f3c30803ec0fb3f3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 6051835217
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308302cc08f02c3040fd00c0c3003070fd
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcf00ff0cc3f300f803330cf3f3
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 9891835217
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c3c03cf00cfc03330000c030300f0c03f30
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff40cfd00ff40f3d000f40c3d00cf400fd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303cf800f3033cc0c3e003080cc2000f8033e
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ccf0cf3c3f0f0c03c3c0f0cc3c30cf
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11171835217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd0030400fd00ff433f0000c030300c3c03ff0
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf03fcc30cf0cf3c0f3e00308003e00cf803f3
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 12451835217
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc003e000cc3033003f40302000c030300030400c2
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf00ffc03c030f00fcc000f030cc33333c3cc300f
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 16291835217
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0c200f83f3f0f40fd00c0c300304302
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 18851835217
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc03ef0cc3f303f430200c0c3003040c2
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 22691835217
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff03fcc003e00fcc30ff00c0803fd03ff400c1000c03030003f400c2
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25251835217
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff00ffc0ff30c3fc33ff000f803020030800c1000c03030003f403f3
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1059835237
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0003300c33c03f000c303030c33f0
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133073ccc330ccc0f30fcc
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b3023c080c20ff73fd3f040fdc3f4302
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ff83f3cfcf33ecf0803e0cf80fe
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1059835257
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30c0c33303cc0fc33f000c0c3033c0ff0
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3f0703d03f43c1c0040c1c3073c1
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08f02030b0c23008302cff4002c00b302
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0fe00f833eccf83fe
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1059835277
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30c0c33303cc0fc33f000c0c3033c0ff0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff73c103070c10f04fc1
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3083c2cf08f02c008302cc080c2
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfcf0fe0cfb33e03f83fe
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1059835477
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x498c0000c0800056712010198000eab4c63000030200003ace260cc58075bcc00000000600cc580001805dde00012300000003201
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x300759b3000d59c58480660eb35c662ee000df58066000058ebbd20000c08000006430200013890c080030003612
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2101044314882) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x751d6759c40018000), (unpackWindows 10 3 5 0x18bbaeef0198662eef4bd26498c63180030000), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2101044314882) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1123835237
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04fcc33303cccf300c1
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2cc08f02030b3fd03f70fd0ff4302
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ff83f3cfcf33ecf0803e0cf80fe
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1123835257
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13330fccc004ff000c0c3033c0c0c
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d0f073c13f040fd
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2030b0c20f0b302c008c020c08f02
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fe0cfb33e03f8cf3
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1123835277
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13330fcc0304ff000c0c3033c0c0c
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd000b0fdcf04fc103f43fd
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3c200fb0c2cc08f0203083c2
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3feccf80fec3fb3fe
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1187835237
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304cc103f4fcc33303cccf300c1
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3083c2cf08f02cff4302cc080c2
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfcf0fe0cfb33e03f83fe
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1187835257
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0b002300b3fd03f70fd000b0c1c0040c1333003030c0c0c3f3303d
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8cf300fb3c23f0b0c23c080c20f080fe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1187835277
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02c00b0fd0008302c304fcc0304c0c00c0c3033300fd
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf3fec3f83fe0fcc03ec0fb3c2c3083c23f080fe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1251835217
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300308003e00fcc00fd000c03030003040302
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 38883217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30803e03040303004302
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 109283237
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f33e300c03e030b0c20cfb30233043020304030c0c300cc304f02
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 109283257
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304cc1000800100c3030c0300c1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 109283277
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08cc100080c100c3030c0330c1
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f33e300c03e3c080c2c30833e
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 109283297
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08cc10c080c100c3030c0330c1
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c003300c33e030b0c200fb33e
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 109291337
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300f8302030833e330700c0304c3000c303000300cd
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 109299337
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33e300c0c2000830200f800d0304cc1c030030c0c0c3000040cd
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 109307337
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c03e0c080c20cf80c13304c3000c3030c0300cd
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 109331337
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0033030cc0cc30000c0c0300c0c03c30
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc304cccc00304c30c333c0c00c33030c0cc
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf800c2033080ccd0f30433c1003340302
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30f30c3c0300cf80f3e0c00c3303
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 109339337
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c300cf83003003080c0200c08003e0c3040301003043030000c0c0303003000cd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 109347337
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c03e0c080c20cf80c13304c3000c3030c0300cd
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 109371337
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30cf8c0303080fd0c0803e030700c3030c3000c30300030cc1
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 109379337
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d3307cc1f0f700cf004c3000c3030f0c00c1
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00fc3e0cf803e0c080c230f8f3e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 109387337
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4cc1f3040fdf0c300c00c303030c00c1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc03f0f833e030803e30f8f3e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 109435337
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f000cc0c3300ccc0cc30000c0c0300c0c03c30
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c103330cccc0030400cc30030cc0c30c30c0cc
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e003080cc2000f80cfd0f30433c1003f40302
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c3cc300f0c330303cf830030f00c30c3
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 109283357
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3030803e0cf80c1330700c00c30303004302
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 109283377
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023304002c0080c100c3030c0330c1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 109283397
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0c200f833e0304cc100c3030c030302
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 109291437
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c133040cd00f303c00c303030c00c1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 109299437
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c1330400dc0f000100c303030c00c1
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c03e0cfb33e3c080c2c008302cc0b0c2
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 109307437
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc1033703c00c303030c00c1
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 109331437
noncomputable def c616tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc030f0cccc00f300fcc3f03000cc33030000c0c0303c0c03330
noncomputable def c616tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f00ffc033f0ccfc0f3f0cf3c0fcf03c3c3f0f00f3c3fcf0
noncomputable def c616tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c616tlll c616tllr
noncomputable def c616tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c3ccf0033c30cf0333ccc0f0f03c3ffc3fff0300f3f03c
noncomputable def c616tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc333f0c0fccc3f0f0fccfcf0ff3c03cf0cf3c0fcf3ff3c
noncomputable def c616tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c616tlrl c616tlrr
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c616tll c616tlr
noncomputable def c616trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc00304cffccfff0fffcccff0f3fc3f3f3fcfc30ff3f3fc
noncomputable def c616trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd30f37f0cd03334cccd0c33730cdcc3040cc130334f0cd
noncomputable def c616trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c616trll c616trlr
noncomputable def c616trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3020030b3fcd3ff37ffcd03f34cfcdccf34f3cdfcf343fcd
noncomputable def c616trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0f30c30f30f3cc303cf83003000f8033e30cf830c3
noncomputable def c616trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c616trrl c616trrr
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c616t⟩
theorem c616tlll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlll.values = true := by
  decide +kernel
theorem c616tllr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tllr.values = true := by
  decide +kernel
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c616tlll c616tllr (by decide +kernel) c616tlll_closed c616tllr_closed
theorem c616tlrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrl.values = true := by
  decide +kernel
theorem c616tlrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrr.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c616tlrl c616tlrr (by decide +kernel) c616tlrl_closed c616tlrr_closed
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trll.values = true := by
  decide +kernel
theorem c616trlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trlr.values = true := by
  decide +kernel
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c616trll c616trlr (by decide +kernel) c616trll_closed c616trlr_closed
theorem c616trrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrl.values = true := by
  decide +kernel
theorem c616trrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrr.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c616trrl c616trrr (by decide +kernel) c616trrl_closed c616trrr_closed
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129
