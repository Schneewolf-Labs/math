import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c630M : Machine 4 := unpackMachine4 2870717217
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c330fbc3e0f0ccfd00f40fd03c4030c0c003133c4c02
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 2872317217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 4150557217
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f83c303f403003c403e
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 15670557217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c330f403003c40fd
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 16950557217
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff03f403003c4c3e
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 502717237
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc7ff31f3cc43f31cfcc40f31c3cc4c0cc000c3000cf0330cf31
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0fc3c30c0f803c3c0f0f33c23cf0b00fdc03c400fd0cf0bf3c2
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 502717277
noncomputable def c636tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3a936c1cd005a4db0734a2e936c1cd28ba41b07340000000060005a0009734016906c1cd28ea41b0734
noncomputable def c636tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16906c1ab400041b0695000136c1a5400041a6281a3a8004dcd0000000328100009698a040000009695
noncomputable def c636tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798708143924) c636tlll c636tllr
noncomputable def c636tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16906c16e68ba00136ada3a8004dab68ea4db06ada3a906c1ab405a4db06ada2e936c1ab405a00136ad
noncomputable def c636tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123a8ba00135b9a3a8004d6e68ea4db05b9a3a906c16e405a4db05b9a2e936c16e405a00135b9
noncomputable def c636tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798776944057) c636tlrl c636tlrr
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798776944301) c636tll c636tlr
noncomputable def c636trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x751cd836908b47360da425d1cd836909745b60da42000ad836868b4700009a62d16d836909d45b60da42
noncomputable def c636trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75160002738b4580009ce5d160002739747026da425d1609b6909d45826da422d1c09b6909d47026da42
noncomputable def c636trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774573054530) c636trll c636trlr
noncomputable def c636trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1cd83614d745b60d8537516d83614c002b60d853751c0002738000012d3030000d834c0cb45b60d853
noncomputable def c636trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x751c09b614cb47026d8535d1c09b614d745826d853751cd83614c002826d8532d1609b614dd45826d853
noncomputable def c636trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599663560787) c636trrl c636trrr
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599606884814) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672324122) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2736c20d8026d6c1a04b40048000), (unpackWindows 11 3 5 0x147528ba00b4751cba38b473a8b5d165a2c0028000), c636t⟩
theorem c636tlll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlll.values = true := by
  decide +kernel
theorem c636tllr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tllr.values = true := by
  decide +kernel
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798708143924) c636tlll c636tllr (by decide +kernel) c636tlll_closed c636tllr_closed
theorem c636tlrl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlrl.values = true := by
  decide +kernel
theorem c636tlrr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlrr.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798776944057) c636tlrl c636tlrr (by decide +kernel) c636tlrl_closed c636tlrr_closed
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798776944301) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trll.values = true := by
  decide +kernel
theorem c636trlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trlr.values = true := by
  decide +kernel
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774573054530) c636trll c636trlr (by decide +kernel) c636trll_closed c636trlr_closed
theorem c636trrl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trrl.values = true := by
  decide +kernel
theorem c636trrr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trrr.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599663560787) c636trrl c636trrr (by decide +kernel) c636trrl_closed c636trrr_closed
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599606884814) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672324122) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 502717337
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330f8f3e33080f103f4fc2cf3330cc330f3000c0c30c030331
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 502717397
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf433103c70cc00c300ccc333cc
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03030cf3e3308fc230f8c03
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 502717477
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25a6281016905c1ed005a4d707b40000000ca068fa00137ac000000006028fa41707aca3e935c1eb005a00097b4
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168004d6f405a4d705bda3e935c16f405a41705bd00000025a540004170695000135c1a568fa41705bd
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68838017) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1e09ae909f47ae0ba422d1e09ae908b4780009a6000a0001238002812da1a000ab836868b47ae0ba42
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1e09ae14c002826b8532d1e09ae14cb47ae0b853000004b4c0c0002e0d303000ab82e14df47ae0b853
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149496916430) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815888012733) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x139ae105c1706812d04d6b82c0048000), (unpackWindows 6 3 5 0x28fa00b47d1e5a3c0028000), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68838017) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149496916430) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815888012733) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 502717537
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f83c333080fd0ff4fc20cc70fccff0ff000c0cf0c0f00f1
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 502717577
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f0c0fd3308fc2cff033100c303cc3f00f1
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 502717597
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c70fc00c303cccf33fc
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cf3e3308fc230f80c3
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 502877217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f703d00c033103c433d
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cf3e3308fc230f80c3
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8183037217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f080fd33f4ffd03c4cf100c03300cc4ff1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3fcfecffbffe3cfbf3e30fbc3eccfb0fe
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 20983037217
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4cc203f4cfd0ff4cf10fc433100c03f003c4ff1
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30fff3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8183197217
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0f0cc3e3cfb00f33080f103f4f3000c0c300cc4fc2
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 20983197217
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0f0cfc230fb03f0ff40f103f4ff000c0cf00cc4cc2
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 504317337
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3e3cf8cf203c40fd3fcbfccfc33cccf0300300030c0c3c30331
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 504317377
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0cff203f4cf230fbfcc0cc7f0c00c3c0cf3300f1
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 504317537
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8cfe3ff8cf20fc40fd0ff4ff2
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 504317577
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c330f8cf23fc8cfe03f433103c7cfc00c3c3cfff03fd
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 8184637217
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8cfd3ff40f100c03300cc40fd
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 20984637217
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c03f00cc43f1
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 566877217
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3e33f8ffe03f43fd00c00f10fc4302
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 8248477217
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40fd33f4cf100c033003c4ff1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 21048477217
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc40fd33f4cf100c03f003c43f1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe0cc8c3ef0fbcfe
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 8248637217
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ffd0cc80fd00c033003c4cfd
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 21048637217
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f43fd3ff43f100c03f003c40fd
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 758557237
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3c3f4c3ecfcc0f1c3c4ccc00c300cf3300fd
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 758877257
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf33008c3e33cc3f3
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 759037257
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdf33303100c3c0c33300f1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c008c0230fbcf3
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 759197257
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33008c3ec0cfcf3
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 759517257
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f030ccc00c000cc033ccc
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff330f8cf303f70fd300bcf3
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 759677257
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403d3333ccc00c0c0cf033031
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf33008c3e03cfcf3
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 760477257
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703df33303100c3c0c3333c31
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cbc3230fbcf3
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 760637257
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cbc3230fbcf3
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 761117257
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc0c40f1c3c70cc3333c0c00c0c0c0333ccc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3c3f4c3230f8cf3
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 761277257
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf330c8c3e33cc3f3
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 2038557277
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3cc3e00fb03ef0f8cf103f4ccc00c00cc03c4cfd
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 3318557277
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 4598557277
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff703e03f4cfd0ff4cf10fc4fcc00c0ccc03c4ff1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 5878557277
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00ccc3ef0f83f333f4cf103f4ccc00c0c3003c703e
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8438557277
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdc0f8ff103f4cfd3f300f100c03303330cf1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3fefff83f3fcfb0fef0fb33e3cfbcfe
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 12278557277
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4cf13fc40fd3330fcc00c0cf03fc00f1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0ccc3f3c3fbcfec0f8c3ef0fb3fe
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 14838557277
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 16118557277
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 17398557277
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd03c4cf100c0ccc3f30ff1
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffefff83f333fbcfe30fbc3ec3fb3fe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 18678557277
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f80fd33f7cfd03c4cf100c3c303333cf1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0fbc330fcccff
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 21238557277
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff43f13fc40fd3f300f100c03f03330cf1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 22518557277
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff103f4cfd03c4cf100c0ccc3f303f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffefff83f333fbcfe30fbc3ec3fb3fe
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 25078557277
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3fc40fd33f40f100c0ccc3f30cf1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3ec3fb3fe
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 3318557397
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30f83f303c403033300fd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 16118557397
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcc3ef0f83f333c40fd00c0ccc03c4cfd
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 10998557437
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c430fc0f3f000f1fffc0f03c000c3f030fcfc0ff3c
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fcf803f30cf3c303e3c3f40cfd3fff40f3e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 23798557437
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d6e01b7b12b7eb62fab4bf6a36c6ef2fdabdb1bbcbf6a000123007a8000bac00000000603b5480001803d6e0000602b7e8003ab4
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb99501eaf6c6f9000000032810000d8eca04003b639acc3d6f17b7b13b5bc5edec4000e002eb3007a8db1be4
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079011421892) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bdb1cee000036c76780003db1d9e000a36c73bafdab62f6ddbf6a000da9407a80036dd01ead8bdb74002800058e
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ec5ed8d7000e01b635eb7e806d8d7000f17b635c0000173383ed6e36c5fd8f5bbdb17f6ed6ef6c5fd80004733383
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055368353782) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56859029) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x36397b6236c5b17c5ed00da002c0018000), (unpackWindows 7 3 5 0x15bf7b5b9eb7bf6a03d40038000), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079011421892) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055368353782) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56859029) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 4598557457
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f40fd33f43fd3fc4cf10fc4ffc00c0cfc03c7c3d
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0fccffefff8ccf0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 5878557457
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cff300cc3f3cfcfff3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 8438557457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3fc7c3dfcf4ffc03c433c00c033033f0cf1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcffff83f3333cf3efcf8c3e3ff7ffdf0fbcfe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 9718557457
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf400fd3ffc4f03d00cf400f13c3c43f3c000c0333c0c3f0f3f1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf033cc03f30c33ff0fefcff8303e3cff4fffdfc0fbfffe
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 10998557457
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333cc3e0cf8f3ef0f7f3d00c0cfc03c40fd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 12278557457
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf00ccc3e3cf83f3fcf40f1f0f4f3000c0c3033f00fd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 16118557457
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcfc3d00c0cfc03c40fd
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 17398557457
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c7c3d00c0cfc3ff00fd
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 18678557457
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f40f100c3c3033f3c3d
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 21238557457
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f1f0f40fd0ff0ffc00c03f033f00f1
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff30f8cfe0ff4ffdfff4ffe
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 22518557457
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3e0ff7ffd0fcfc3d03f4ffc00c0cfc03c7cfd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 23798557457
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d03f40f100c0cfc3ff03f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fefff4c3e33f8ffe
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 25078557457
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3fff4c3e33ffc3d03f4ffc00c0cfc03c7cfd
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 2038557477
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3ef0f83f303c40fd00c00fc33f0cfd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 3318557477
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 4598557477
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c0cfc3ff03f1
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ffbffe0fcfcfef0f80fe33f83fe
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 5878557477
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f3f0f8033003c0fd33f4cfc00c0c3003c4c3e
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8438557477
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0fcff3ef0f8f3ef3f8ffd03f4cfd3ff00300cc0cfc03c4c3e
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 12278557477
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f4cfc00c0cf03fc0ffc
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3330fcfcfe3ff4c3ef0fbffe
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 14838557477
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 16118557477
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 17398557477
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff8ffd33f43fd03c403033f0ffc03f4c3e
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18678557477
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c3033f00fd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 21238557477
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc40fd33f4ffc00c03f033f00f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3e33f8ffe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 22518557477
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f40f100c0cfc3ff03f1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3e33f8ffe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 25078557477
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fffcfe30fbc3efff80fd33f4ffc00c0cfc03c4ffd
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 10998557497
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f83f303c403033f00fd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 23798557497
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f333f8ffef0fc0fd0ff4ffc00c0cfc03c4c3e
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 2102557277
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00f8c3e0fcc0fd00c00cc03c4cfd
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 2102557297
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f83f3003c0fd00c00cc03c4cfd
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 2102557397
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3cc3ef0f833333c40fd00c00cc03c4cfd
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 2102557477
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e0fcc0fd00c00fc03c4cfd
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 2102557497
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c3cf30fbc3e0fcccf103f40fc00c303003c4cfd
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 5942717217
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0230f8cfd03f70fdf3f70f133c4c3100c303003c7cf1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 5944317217
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3230fb0fd33f7cfd03c70f100c3c3030c40fd
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcc00f0fcf3f33fcc0cf
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 12342557217
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cffffbc3ef3f83333ff40fd33f4cf100c00f13fc4c3e
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 14902557277
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 14902557297
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300f100c0c3033330f1
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffff30fcf3f33fcf03f
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 14902557477
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 14902557497
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fcc3e0fcc3ff33f40f103f4cfc00c3c30f3f3cfd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18742717217
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fd33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0fbc330fcccff
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18744317217
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c30f0c40fd
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 3510717217
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008c3e33f40fdc3f7cfdf3c70f133c703100c303003c703d
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 3512317217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c3ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 4790557217
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0ff4ffdc0f8ff103f4cf100c00f10fc4cfd
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3fffe0fccccf0ffb3fec3f8cfef3f8ffe
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 8630557257
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f83f303c40300c300fd
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 8630557457
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3fc40fd33f40f100c03300cf0cf1
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3fcfef0f8f3efcfbffe
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 16310557217
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f83f3f0f403003c40fd
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 17590557217
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0fcfc3e3ff4c3e33f403003c40fd0ff4cfe
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1206717257
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3fd0f08c3e03c403d00c00cc0f300fd
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 1206717477
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1208317237
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fdfcf3000f1c03c433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f30c0f803f3c0fcf3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1208317257
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f40f100c0ccc3f303f1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fc8c3e33f8ffe
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
