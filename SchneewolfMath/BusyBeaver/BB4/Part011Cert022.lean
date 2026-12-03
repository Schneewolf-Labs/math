import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c626M : Machine 4 := unpackMachine4 862705287
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032003cb303d000f4303d000c8f00cfc030f0000000030000c0300001
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccfc0ce300cc00ce3c3cbf0f23033bc033
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 888305287
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf04300c0000030003c0000001
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc00fe303fb30320c0f7303d000c800f2
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1025905287
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4c0c3c30cc00000c003c00fc0
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc0f20cf40320ccb033
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1109105287
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03203cb00e0004cc10000c00303003d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1112305287
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf304c01f004cc1f0300010000c003033001
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2c0380f2c0f4032c0cb0f2
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1115505287
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d3304f0c0004fc1f303f003303c000000c003c00c0c
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333c3cf0cecc380cec0ccf3203c8c323cf40320ccb00e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1141105287
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f4f0c0004cc13300fc00000c003c00c0c
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcf3fec0cf333c0fb33e00c833203cb0fe
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 2497905287
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf03cb03333cc00100f4c0c0000c000330032
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 3777905287
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc80f203f403dc0f70fd0004cccf330c0c0000c00f033001
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fcf3c03f3cfc0ccff2ffc83f233cbcf2cfc8cf3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 8897905287
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300013c00cc00000c000c00fc0
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf3cfccff3c0cf33300c833203cb0f3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 10177905287
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x10ff333fcc0cf3030cccc33333cc0fc33300c3c03330000000030000c030ff0c
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2000c80f3d33cf4c032000f43f01cfc073301cc004330103c04c03d
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f33c3ccc3f30c3ccc033f00cf30f303fc803f230fc83cf2cc3c80cf2cf3c8cff2
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf03f3c33cfccf3ccfcf00f3cc00f3033f3ff3f3fcc3ff33ffccc3cf
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0xfcc3300), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 11457905287
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c000403d3300fc00000c003c00c0c
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3330cc80f2c0cf0f3
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 15297905287
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d00c8001c00403df030ccc0000c003033ccc
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffc0cccf3c3c8cf2f3cbcf3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 21697905287
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf433d0004ccc3f3030130303c03f00f000000c003300f0c
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccfcff3c0ff0ff33cf333c3cc3f20cc80f2c0cf3f3
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 782705367
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc004c0100f7c0c0000c003030001
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c038c0e00cccf2c0c80f2c3c800e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 110705367
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c013033c0c00030003000001
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f03e30fbc3e33cbcf2c0c80f2c3c803e
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 174705367
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c00403dc0f7c0c0000c003030001
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c03ec3c8cf2f3cb03e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 238705367
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300010000c003033001
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c03ec3c8cf2f3cb03e
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 814705367
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0100f703df0300010000c003033001
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3ef0f8c33f3c803e03cb0f233cb03e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 5889905387
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc004c0100f7c0c0000c003030001
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0cc00fc03ccf2c0c80f2c3c8033
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 12289905387
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f00403dc0f4001c004c0c0000c00f030c01
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc33003f00f00cf033c3c8cf2f3c8c33
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 15361905387
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c01f00403df0300010000c003033001
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fccf2c0c80f2c3cbcf2
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 16661105387
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c0004cc0f300c0c0c00f000000c00f003f00
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3203c80ce00c8c3230f433d3cf4332
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 17985905387
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c013033c0c00030003000001
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03f33cbcf2c0c80f2c3c8c03
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 18049905387
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c00403dc0f7c0c0000c003030001
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc03c3c8cf2f3cbc03
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 18113905387
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300010000c003033001
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc03c3c8cf2f3cbc03
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 18689905387
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0100f703df0300010000c003033001
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3ff3c8c3303cb0f233cbc33
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 94705427
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0c03200f4c3d03c8c3c0007c000000c000300301
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 158705427
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303003803203c80ce00f40010307c000000c0030f0c3d
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 222705427
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc3d00c80f230f00010000c00f00003d
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 414705427
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cc80f20338f3d00f4c3d0cf4032
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 478705427
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cc80f20338f3d00f4c3d0cf4032
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 542705427
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cc80f20338f3d00f4c3d0cf4032
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 606705427
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c80ce000c03230f433d3cf4332
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 734705427
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20338f3d00f4c3d0cf4032
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1054705427
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33203c80ce0cf4f3d0c0403d30f4032
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1118705427
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307cc030f0f3c3c03f000000c00f000cc0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc00e0c380ce00c833230f433d3cf40f2
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1182705427
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20338f3d00f4c3d0cf4032
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1246705427
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f203383333cf403200f4c3d0cf4332
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 126705427
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330f403203c80fc0007c000000c0030f003d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 254705427
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d00c80f230f00010000c00f00003d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 446705427
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f0cc0f300fc00c00f000000c00f003f00
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe0cf4f3d000403d30f4032
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 574705427
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe0cf4f3d000403d30f4032
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 638705427
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030f0c0f203f80033cf403200f4c3d0cf4332
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 830705427
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f303c8ffd00c80fe30f400100f7c000000c0030f0cfd
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1150705427
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc0f230f403203f80010f07c000000c0030f003d
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 1278705427
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccc3d00c80f230f00010000c00f00003d
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1905447
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2c0cb03d00c80f2f004001c004c3c0000c00f0f003d
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 20494705467
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f430100f7f3cf0f0f3c0007cc00300cc03c000003003c00fc00c3c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cffcce0338cce00fc0f20ccbf3200c833d3cf7f3df0cbcf2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1310705467
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc338030f3c0c8f03d000c800f200c04303c00007f00000000300000300003d
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 3870705467
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 7710705467
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c00007fcc0fcc03f0c00c0f03c00ff003f000000003000030003300
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00c3c00f23f0c8f3320c33800323c0c8fc3d3c0f40c3d3ccf40c32
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 10270705467
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1000f4303cfc303fcc00f0f3fc000cc03f0000000030000f003f300
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccc800f20c338f032030c8f33d030f4fc3d000c8fc32
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
