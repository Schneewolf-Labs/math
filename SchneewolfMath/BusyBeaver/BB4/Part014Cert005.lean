import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c623M : Machine 4 := unpackMachine4 3317585207
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c040001c0007c001c0f03c3c000000f00000f00f3c0
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8cf3d0fcf73f3d300f4303df3c04ff01f0f07303d
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200449) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fbc3f2003fb00fecf3c803f20c3cb30f20f3cb03f2
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0c33f30cf0f33cf00fc33fbccfe0c0ccff0f
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0x3f30fcc00), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200449) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 4597585207
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x448002c9d4d92000b27400000022016c122cd7563b048b35d5800019aa8804044804fd586c12013f562c93800010000000000400893800010000002cd5443b04804fd58
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20b354aa001afd4fb080020059aa6826c00012280003f53692826c0166a99bd866ba9a5ef619aea697bd809fa9a5036027ea695bd809fa9a503619aea694002000048a
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 547334565) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bd80b354eaef602cd53a9bd8004f4ea826c0009f980d8004f4eaef60013d3a9bded753ec2ef7b5d4fb08006d753ec26f7afd4fb0bbdebf53ec2037b5d4fb0889b00027e6
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1120166d5fb048059b57037b9aea13dbdee6ba84fef7b9aea13c0de89fa84f6f7a27ea13fb048002b3f4d920000e0db048002b3f001a27ea13fbde89fa84f
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829635) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59793292994) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae84fd0059166a013c0010000), (unpackWindows 14 3 5 0x3bdeb7bd037b04dbbd837b003600035364f6096c1202240020000), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 547334565) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829635) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59793292994) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 5877585207
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000048a0008015629a5770002aad0112000aa753270002aadbddc000aab40000ab1610000000088064e58000100000000004008938000100bb960000400000562c201
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x257b8002757bdee0009d5c8990002757bddc000162c04480559474cae0009d5c04480003834c9c000162e57b8055bba22640156ee932b8055bbabdee0156eea577000058b
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 548082866) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xaa2ac40010000), (unpackWindows 10 3 5 0x2f7bcaf74cae44caf774aee4c9c02240020000), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 548082866) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 9717585207
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333d0f0f4033d0c0f40f01000f40c3d00f00f0c03f300fc0000000f0003cc000001
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0f03c33330c03c330f0c0cc00fe033f80cf2030c800f200fc83c33
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 10997585207
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc83c3d0ccf40f010000403010c0f4fcc03c3000cc03cc0000003c000fc000030003c0
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c330f0c33c300f0f0cc33330f03c0cfe00cf800fe000f800f2033c803f2030f83033
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 12277585207
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30033003cc003c000000030003c000fc00
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf40c3d0f0f4003d00f00000103c04303d
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c628tll c628tlr
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c030f0c33c300f0cccc000f0f03c0c33000cc3033003f80c32003c803f2033f83c33
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 22517585207
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe03c83f230cc3fd30f40fd0004000f0003c00c04032
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 23797585207
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff83f203f8c3300c830130f43c00003c0000040f2
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 760785207
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f83c10003c000004c3d
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 3323985207
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cb3fd00cbcf2f0f703d30f40010003c00c0070fd
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc33f03fccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 4603985207
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8cf2f3cb3f200c8c3df0f40010003c00c007032
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc33f03fccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 5883985207
noncomputable def c634tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d30f7c3d00070010000c00f00003d
noncomputable def c634tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcbff203f83f2c3c8cf2f3cb3f2
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c634tll c634tlr
noncomputable def c634trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cc00f3ffbffef3f83fecff8033
noncomputable def c634trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tll.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tlr.values = true := by
  decide +kernel
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634trl.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634trr.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 16123985207
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3333fc3fe03f8cfe3ff8032f3f7ffd30f4000f000001f0f43f2
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 17403985207
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3333fcffef3f83fefff80fe0fcbc3e30f4000f00000100c8cfe
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 18683985207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83f203f8cfe30f7c3d0003c000004032
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ffbffe30cfc3f
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 767185227
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303df0004303dc0007f0cc00004c001cc333c00c0c330f00000003000030030f0cc
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccc3f3f0fcf33f300fcfc0fe0c0cf00fec00c800fe303fb03f3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 767185267
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8c03e0c0f7303d000c830ccfc330f00c00000f000fc0300001
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfccf0f3fc3cc03f3cc0cc30f3003fbc0fe0c0cf30f3
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 767185327
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c0c33f0cf30000c0003c00fc00c0c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cc33230f4f3d00c80fe
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 767185367
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f43c3d0f330330c0c33000010c030f0c03f300fc0000000f0003cc003c0c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300fcc33330c0cc3c33003cc033e003f8003e000c80c32030f80cfe
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 767185567
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330fcc03203f83fe3ff00010003c0033f0c3d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1986393367
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03230cc0010003c000030c3d
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1986393567
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033f0f2c0c80f230ccc3dc004c0100f0000c003c000004032
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 3266393527
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f03c003f00fc000000f00000f00303c
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c04fffc000040ffc00ff033fc3cff03ffc
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8003200fc8c3fd300f4303d303f4cffd
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c3ff3003cc30f30cfcc00cf
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 4549593207
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e30ccc3d0003c000004032
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 4552793207
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e30ccc3d0003c000004032
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 4555993207
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e30ccc3d0003c000004032
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 4565593207
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e30ccc3d0003c000004032
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 4568793207
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e30ccc3d0003c000004032
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 4571993207
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e30ccc3d0003c000004032
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 4584793207
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0c803e30ccc0130f40010003c00c004032
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 4587993207
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc33c0f8c33033cc32f0f4032c004000f00000130f403e
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 4591193207
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc3d0003c000004032
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 4597593207
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc070c00003c000300001
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033f0f200cb03203c803e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 4600793207
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c803e30cc0c10003c000004c3d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 4603993207
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30cf0f200f8c0fc0c8c3d00c80010003c00c0040f2
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 8386393247
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x928e000ae940468002ba5000000088040005e902016e640001425b990af48282372000a5708d4800010000000000401474800010000002bd2041cdc800295c
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x468057cd3cb9a015f34c0468000483cc94015e87c0020057a3700082bd1b09b970af46c273737a41d27325000038200080001a2a4a38000483
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 609044989769) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bd00010000), (unpackWindows 10 3 5 0x1cdc91b96e64dcbb2e6808dcc95251c0020000), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 609044989769) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 8386393267
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cc0003300ccc00f000003c000c03f00
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c01f00403dfc300010c3330c3c33001
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c659tll c659tlr
noncomputable def c659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf33203cb0f200cb032f0f4f3dfcf4332
noncomputable def c659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3ccc0f03cf0f333ccf0f
noncomputable def c659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c659trl c659trr
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659trl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659trl.values = true := by
  decide +kernel
theorem c659trr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659trr.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c659trl c659trr (by decide +kernel) c659trl_closed c659trr_closed
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 8386393467
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8f3dfcf4c3dfcf0001f0f433c30f3c3cfc00000f000300f300f3c
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff03ccf3f3cff0f3cccc33f0cccf20ccbf32f3cbf33
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 8386393547
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0007c3cfcf3cfcfc03cc00003c000c03fc0
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3333ccff300c83323cf4cfd3ff4c33
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 9666393247
noncomputable def c662tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00100c040001c0004c001cc030f00c00000f0000c033f00c
noncomputable def c662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f4003dc00f4c03dccc04f30130c07c3010cc07f301
noncomputable def c662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c662tll c662tlr
noncomputable def c662trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3303cfc0f20c0cc00f3003cb00f2cc0f40032c00c8c0f2
noncomputable def c662trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c00cfc033cc0cffc3cc300f0c3cf30f33c3cf300f
noncomputable def c662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c662trl c662trr
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c662t⟩
theorem c662tll_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tll.values = true := by
  decide +kernel
theorem c662tlr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tlr.values = true := by
  decide +kernel
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c662tll c662tlr (by decide +kernel) c662tll_closed c662tlr_closed
theorem c662trl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trl.values = true := by
  decide +kernel
theorem c662trr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trr.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c662trl c662trr (by decide +kernel) c662trl_closed c662trr_closed
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 9666393267
noncomputable def c663tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004f0cfc30001f300c0c0003c00fc03c0c
noncomputable def c663tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d30f7c3d0cf403dcc04f01fc0703d
noncomputable def c663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c663tll c663tlr
noncomputable def c663trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303cb0f230cc332fcf4032c0cb332
noncomputable def c663trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0fc3cccf3f3ccf0f
noncomputable def c663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c663trl c663trr
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tll_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tll.values = true := by
  decide +kernel
theorem c663tlr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tlr.values = true := by
  decide +kernel
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c663tll c663tlr (by decide +kernel) c663tll_closed c663tlr_closed
theorem c663trl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663trl.values = true := by
  decide +kernel
theorem c663trr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663trr.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c663trl c663trr (by decide +kernel) c663trl_closed c663trr_closed
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 9666393447
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03d0c0f7f30100c04f301000f400013c004303c00000f000fc0f3f001
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff033c300f3c3cff0f3cc03c3033cc0cc00f2000cbc032f03c800f3
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 9666393467
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1f0f0f3cfcf3cc00003c00fc00c3c
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf3d00c833d00f4c3df0f4f3d
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fcccc33fcc80f2f3cbc33
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0ff3ccc0ff03ff0f
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 10946393227
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f4f001fc004303d3c033f00c00003c0003c0000001
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c30f3fc3cc00cffccc83033f00c803323cccb3033
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 10946393247
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00cbc0010c0f7303dfc030000100000f0003c0330001
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cff033f30f3fc3cc00cffccc83033c0ccbc3323ccc830f3
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 10946393267
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c0f7303d000cbf00c00000f0003c0300001
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff0f30033f30333cccbf3320c0cc30f3
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 10946393287
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf0f3fc3cc303300ccbc0330c3cc303d00007c03d3c0300000cc000f000fc0300032
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 10946393327
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc0cf00c833230cfc0c000400c0003c003030c3d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 10946393347
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33230cccf30004c3d0003c00f030032
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 10946393447
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fc004303dcc0f7f03c00000f0003c0f00001
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf0c3cff0f30033c303300cc8f332fcccb3033
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 10946393547
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3033cc3300c833233cccfd0004c3df3f0000f003c3cfff0ffd
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 12226393267
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300013033c0c3c33f003303c000000c003c03cc0
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332fcf4032c0c833dccf4c3d00f703df0f4f3d
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccc0f3c3cc333ccccc3300cf033f0ccf33
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0f033f0cf0c3f30fc03cc0ff03cf0f
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 12226393467
noncomputable def c675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3cc030f3c3c3c03f000000c00f000cc0
noncomputable def c675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf7f3d00cbc3d000403d30f433d
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c675tll c675tlr
noncomputable def c675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf33fccc0f330cfc33fccbcf200cc333
noncomputable def c675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c30f003cc0ff03cf0f
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tll.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tlr.values = true := by
  decide +kernel
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trl.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trr.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 16066393207
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00c8c330004000f000c3d
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 17349593207
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc0e00cb03230cf0013007c0000030000004c3d
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 17352793207
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0e30cc0ffc004c3d0003c000004032
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 17355993207
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0323038c33c004c3d0003c000004032
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 17371993207
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0038c0e30ccc3d0003c000004032
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 17375193207
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c8c32f0c8c3d0003c000007c3d
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cfc3300ffc3f
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 17381593207
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30ccc3d0003c000004032
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 17384793207
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33fcc3330fbc3e03fc03230f7c3dc004000f000001f007032
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 17387993207
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfc3e30cc0fff0cbc3d00c80010003c0030f4c3e
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 17391193207
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f0f8c3303ffc3d00c80010003c0030f4c3e
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 17403993207
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0fc8c3ef0f8c3d0003c000004032
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33ffffef3f83fe3ff8c33
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 17407193207
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30ccc3d0003c000004032
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 18626393207
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d00c80010003c0030f4c33
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 21186393247
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xe4510000945c00010276160d1144e09d858341114400025170000009d6d2100000000000800a1c90000020010d2400000801145409d6d228
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x39145d6d23944010d00009d2511145d6d23945145400000a0944e44009d51f000000000840100001d6d21005428700009d25
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1172528649340) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50a1c0000240c000409d6cd4a45138275b3529150a000007023915000025dd4011800275f8544e60009d7e14000400000d0a
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x44e34009d85bd144e09d7d16300434009d85bd13910025d15345428009d6c7c000400275b37004440097454c000409d7d163
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1155346204931) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 75127567980405) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0x274275b000080000), (unpackWindows 11 3 6 0x1145439144445144e44011145138010d454294287000100000), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1172528649340) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1155346204931) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 75127567980405) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 21186393447
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd000430130f40fc0003c000f003fc
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3300c80f20fc8c3f
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 21186393567
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3303c83f230fcc3d000430103f0000f0003c00ff0032
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 22475993207
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0338c330f04c3d0003c000004032
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 22504793207
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c80fe30cc3c10003c000004c3d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 22507993207
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab8aaf8b5bb6e2abe2d6ed48002a9d0000f8cd4a40004e33529000000088040000aaf5110000000040089380001006a4e00004000448002a9d
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab8aaf6c6bb6e2abdb180050055bbe55da0156ef9b768055bbe00080001229576800048abb6ef8ce2d40abce338b5bb6f38ce2d5b76800048a
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46101903541) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab80026d6bb6e0009b580054671bce55db19c6f39b76c671bce001557c6f39576d5f1bcebb6ef8cdb180abce336c6bb6f38cdb19b76d5f1bce
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ddb19c677db76d5f19df001519c677d576c6719df6dda0155e9c00555f19dfbb520000e0c00200557a755da0155e9d576d5f19df
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829635) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46101903046) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab38cdf19c671abe22abc0010000), (unpackWindows 9 3 5 0x5db702aedbb5576800abb5202240020000), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46101903541) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829635) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46101903046) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 22520793207
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c80fe30cc3c10003c000004c3d
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 23755993207
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff03383ce30cc0320fc80010003c0030f400e
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 23759193207
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3ce30cc0ff30f40320003c0000043f2
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 23768793207
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccff30cc0ce0f38c3f03c8c3d00c80010003c000c043f2
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 23784793207
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3fe30cccff00c8cfd3ff40010003c0030f43f2
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 23787993207
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00cbc320fc8c3d0003c000007c3d
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cc0ff33ffffef3f83fe3ff8c33
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 23791193207
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fe30cc0ff30f40320003c0000043f2
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 23797593207
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3303f83fe30fc0f230f40320004000f0003c00c043f2
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 23800793207
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3303f83fe03fcc3d00c80010003c000f043f2
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 23803993207
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe30cc0ff30f40320003c0000043f2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 25026393247
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x32c3f73fd30f7001c0f7c3dff33ccc3f33c0c0003c003330001
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 25026393447
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f300c8c3303ffcfd30f7c3d3ff0000f000cfc0007ffd
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2306273247
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04001c004c01c3000cc000300003030cc
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3c803330cf0323c0400d00c80f2
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 3586273247
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0040cc00000c0c3030cc
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0f23c0400d00cb0f2
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 4866273247
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c040cc00000c0c3030cc
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0f20034032c0cb0f2
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 8706273247
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00c80f200cc0010c0400c00000c0033000d
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 15106273247
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0cf030fc00f033c0ff030c03303c000000c000303cc0
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0400d0c073013c07fcc0007cccc330ccc3f33001
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2cf34032c3c8f0dfc3430d3037c0dcc370cd
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc3f3cfcc0f3c0ccc33c3cc03f
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 16386273247
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001f00430103330cc00000c0c300001
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c803330cf032fc0400d00c80f2
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 17666273247
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc07ccc000700103330cc00000c0c300ccc
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330ff0f200ccc3300cbc32fc0400dc0340f2
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 2306313247
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc330cc003300c00003000cc030c0
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x373013c04c01cf30001c004301
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb33203cb032cc340cd00c8332
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccf3303f333c0ccc330cccf33
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 3586313247
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c04c301c0004c00100c0400ccc033300c00000000c0303000001
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300f000cf00330c0cc00f2c03c80032ccc04000dc00c8c0f2
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 4866313247
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3400d0c37301c0043013c073ccc3303cc330000003030c00330001
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f33ccc0fccccc330cccf3300cc0f2c3c833200cb032cccb033
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 8706313247
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00c80f200cc0010c0400c00000c0033000d
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 15106313247
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f30cc03f03c8c0d00c80330c040cc0007c000000c00030000d
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 16386313247
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4ad9ae869011766bb596b05d9aed6522f200021640490000b25cc240002c960bc8000859000000088048bc82cd74082f20b35d01798000991c0000000040000002cd710000800264b000059ae201
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x80059b2d79800166cb0116005b2dc95835daaaf8560d76aabeb058016cb70116000120e15802cd5bacc0e000120c00202cd5ba5e600000e08002000058a25600b356e800235daaaf
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957850110057) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2d66b81668000), (unpackWindows 11 3 5 0x105e48bcd615012abcc215812b0ac16022c0020000), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957850110057) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 17666313247
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cc0f200cbc3200cc00d0004301333000003000ccf33300d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 2306369247
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c330001c0070c0000300003000cc
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f230cc032cc04f0100f7032
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 3586369247
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0f230cc0323c0403d03c83010007001033000003030c0c333301
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 4866369247
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0040cc00000c0c3030cc
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f230cf0323c0403d00c80f2
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 8706369247
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03d00c80f2033000100000c00030301
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 15106369247
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f30f403203c80010c040c00003c00033003d
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 16386369247
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010007001f0040cc00000c0c3030cc
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb0f230cc0323c07f0100f7032
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 17666369247
noncomputable def c727tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c330fcc0ff30000ccfc3000cc00000000c03c3003cc0
noncomputable def c727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d00c04003df00f7fccc033303ccc3f3300001
noncomputable def c727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c727tll c727tlr
noncomputable def c727trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23c0cbf032003cbf33df0cf4333d3ccf40032
noncomputable def c727trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0c0fff03f0ccfc3033033c8fcf2ff3cbf033
noncomputable def c727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c727trl c727trr
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c727t⟩
theorem c727tll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tll.values = true := by
  decide +kernel
theorem c727tlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlr.values = true := by
  decide +kernel
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c727tll c727tlr (by decide +kernel) c727tll_closed c727tlr_closed
theorem c727trl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trl.values = true := by
  decide +kernel
theorem c727trr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trr.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c727trl c727trr (by decide +kernel) c727trl_closed c727trr_closed
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 6146385247
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8003d00cf40f3d0ff0000cc0000030c00cf000001
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f33fcc300f0cc3cc0f3033c8c0330c0ccc3f3
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 2306393247
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c04cf0100007000103c04c00c0033303c00000003c030f0300cc
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c3033003cf00f300fcb03f2cfc04003d000c8c3f2
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 3586393247
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd003f4003d300f4c0fd0000403cc03f300fc00000003c0003300f01
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0ffcc33f303fcc30cf0c3cc3033003cc03f233ff4003203fc803f3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 15106393247
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c070f01000070001f0004f00c0033303c00000003c0f0f0300cc
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff0c0cc00f3c03cc03f2c0fc800323fc04003dc00cbc3f2
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249601) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249601) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 16386393247
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30ff000c803f20c0cc0f01000f400cc0000003c000004f03d
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 2319041267
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04001c004c01c3000cc000300003030cc
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003803330cc0f23c04032c0cb0f2
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 3599041267
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0040cc00000c0c3030cc
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cf0f23c0403203c800e
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 4879041267
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c040cc00000c0c3030cc
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cf0f200cb03203c800e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 16399041267
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001f00430103330cc00000c0c300001
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f003803330cc0f2fc04032c0cb0f2
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 17679041267
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc07ccc000700103330cc00000c0c300ccc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330ff00e00ccc3303cb0f2fc04032f0c800e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 18959041267
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc04001c00430103330cc00000c0c300ccc
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00ccc33f0cc00e00c80f2c3cb00e
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 3615041267
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c04c301c0004c00100c0400ccc033300c00000000c0303000001
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300f000cf00330c0cf00f2303cb0032ccc040032003c8000e
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 17695041267
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cf00e03c800e00cc0320004301333000003000ccf333c32
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18975041267
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3f00cc00ec038c3300c80010c040cc00000c033300f2
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 2357441267
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c330001c0070c0000300003000cc
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3c803e30cf032cc04f0100c80f2
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 3637441267
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03e30cc0f23c04032c3c83010007001033000003030c0c333301
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 4917441267
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0040cc00000c0c3030cc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30cc0f23c04032c0cb0f2
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 16437441267
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010007001f0040cc00000c0c3030cc
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c803e30cf0323c07f0100c80f2
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 2367041267
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c04cf0100007000103c04c00c0033303c00000003c030f0300cc
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf0c0cc00f3c03cf03f230fcb0032cfc04003200fc8003e
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 4927041267
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f800fe03fc8003200fc8003e0000403cc03f300fc00000003c0003300f01
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0ffcc33f303fcc30cf0c3cc3033003cc0ffe00ff8c3fe33ff803f3
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 17727041267
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00003c00333ccc
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fb03ef0f83f200cbc3203c803e
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3303cfffef3f83fecff8c33
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffcc3f0fccff3ffcccff
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 19007041267
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f803ec0f80f20c040320fcbfcc0f30fcc33300000f000ccf330001
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3fffccc3f33fc3f333cfcf3f0cc3fecff8c3303ccff3
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 6146305287
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc0004ccc03330cc0f303c0cf030c000000c03300fc0
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f230c833203cb30d00c8f010c073010c37032
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcf0f3fccc0f333cc333ccccc3300cf033f0ccf33
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 6146385287
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d000c8000100c04033d0cf003fc00000000c00c30000cc
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3ccff30003c300f0c0ccc0f3033c80033300ccc3f3
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 1026241327
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33230ccf330f3000100003000330032
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 2306241347
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0f230cf0323c0403203c8301c004c01c330000c0000cc0007301
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3586241347
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0f23c04032c3cb0010c070cc00000cc0007301
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 4866241347
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03c8032c0cb0f2cc070010c070cc00000cc0004f01
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
