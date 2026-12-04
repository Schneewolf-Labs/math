import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c496M : Machine 4 := unpackMachine4 830251217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c070f000c3030ccc33f0
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e00cc3023f04c0d3c3403e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2110259217
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f010304c0100c0330c007301
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03303ccf023c34c020c0803e
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 8510259217
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c03303ccf02300830200f8c0d03070c1cc04030c004c013c04f0d
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 14910259217
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30400dcc04f0103070013004f3000c0c300004301
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcf0200f80330008c020c34f0d0334302
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 21310259217
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1c304c0100c00f0c007301
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f803303cc3023034f0d3008f02
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 8510267217
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dc0080c1f304c0df004f0100c03303007f01
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc333ccc0f330f8f3ecc0b0c200f8033
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 21310267217
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0df3043c1ff04f01fc04c0100c03f0f0040c1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00ccc333ccc03e30fb0c20c0b302cf08f3e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 830275217
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03730c10c037300d0cc073301000c33001cf00400c1
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f80302300fbc03eff034f30d0f0373c0d3f037f30d
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccccc33f30ccc333300cfc033f30f8c33ef0cf80c33
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccf0f3f03cc30f3cc3cff0f3
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 830331297
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x123246b95f578011ae59d5e0046b96aa98003ab5aaa60001a340048064b194d5e0046b96aa48000201026a019151009c80648d8abf20002240000000018054da000060153a800050cabea00015100000003201
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54ea026deac09a809b7ababea026deac00012db4839d54000120c0000c864834d54000e64c0000c96da67d54001369a7550004da600000190c09f578004ced9d5e00133b40048c96ced4d540013699f550000483
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158180077) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xc9600c800100018000), (unpackWindows 12 3 5 0x54eb57d409ad5539d5efabd357ceaa7d549aa80048000), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158180077) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 830331337
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c000c00c3c30fcc0c0c
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200f80333cf4cfd3c040c130f4ffd
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 830331537
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f33ff430200f8c3d3cf40c13004f010f04cfd
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 8510339217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c0100c03303004f01
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303ccc3e3cf430200f8f3e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 21310339217
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fc040c1f307c0100c03f03004f01
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf803303cc03e30f4f3d0c08c3e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 2110347217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc130f4f010304cc1c3c33f000c3030ccc0c01
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c33e00cc0f3f30bfc2f008302fc0803e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 830371437
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3f3c03f3cfcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc3023ff7ffd00f8f3d33f40c13004f0130f7cfd
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 5956643257
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c08f00200c083002c0f04c002cc00830c10030700c1300300030300c000f0c000403c1
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c38300e00c3833c20c30b30c2ccf0b3f0233c083f0203c083302ccc08f302c3c08ff02
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cccf33003cc0f33c0cccc333c3ccc3c33c30cccc330c0cc0033c00ccc033030cc0333
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f03c3f0f0fc0c3c3c0f00c3cc30fc303c300f0303f000fc0fcc000f3003ccc0f
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xccc00), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 5956643457
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c083f0200c0830c100f04330200304c03ccc004c030000c30030003c0c0c1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c03f303ccc00f30303c30ce030cc300e0cf08c00e00c380333
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 3 3 2 0x3300), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 5959843217
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f3003c0333038f0e0cccf0230083020304030c007301c304cc2
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 5988659217
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0c040c1c307cf000c3c30fcc0001
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c008ccd0c3730dc334fcd
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330f8f3e00cff020c0b3023c08cc2
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0f0c3c00f0ccf33303cf00f
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 5988667217
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdc030400cdc0334f030000c03030cc0c000c1
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e3cc0830c2cc308330200c0b030230c0b3302
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3330f0cc0333c0ccf0c33300f8303e030cccc33
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3c030fc0c3ccc0fc03cc0c0fc303c3c0f
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 5988675217
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0bf020c08c02f00b30233340c1c307f3000c3c30f3c0fcd
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3f0cf303c00fc03c30fccccc330ccc03330f8f3ec0cc0f3
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 5988699217
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x189800361200120192068000006430206303a5b58718c0e96d61c626000163818c0074b4dc63001d2d340000003201000000006031358000180c626000e8b400c0e96d61
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc8648300016d7120c18fd2da87200134b6a1c800fd2da872c63f4b6a1cb18c52dae6206263a599a800c52dae62c62601d1d6800052dae6206314b6b98b1898e9666a
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404164249426) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc52ccc4f06314b3313f18c52da9c300314b6a70c18c52da9c3003001b313f18c00039bbc63001d26ec18c0e969b300016d4309c18c00039b3c6303a5a6cc00c00649c3
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6316d431ff18c5b50c7fc6316d73f8c0005b50c7f00316d431fc0005b5cfe300316d73f8c18c0e8ec4f063001bb13f18c006ec4fc6303a3b13c18c5b5cfe3
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404922145871) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13175847) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x296d0e9600e801900018000), (unpackWindows 5 3 5 0x6318063000631898000), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404164249426) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404922145871) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13175847) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 5988715217
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f00c3c03330c0f80c33003cc03020cc0800c1000c0f0300c33430c2
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 5988739217
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7f3df307c3d33f7c01fc07f3000c3c30f3c00c1
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c333fcf803303ccc3ef0f8f0230083023308f3e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 5988747217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33023c3f7f0fd00c0800c1000c0f030fc0c030fd
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00f30303c0c330c0f8f03efc0f80333
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 5988755217
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70c133f7cf000c3c30fcc00c1
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308f02fc08302fff4c02f00b302
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333ccccc333cf8033c0cfc33
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f30ffc3fc0f003f00f303c30f
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 5988795217
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e00c0833020c30830fd000c0f030003043002
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0033c000f030cc0333003cc0c0f
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 5991843217
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f3003c03330f8f3e0cccf0230083020304030f007f01f304cc2
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14916667217
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc30e00ccf02300830200383c10fc00c13cc003030c033003c00cd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 14926267217
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd33c00c1c304f3000c0c30f0c3f30
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f020c0b3023c08c0233343cdcf37c02
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333c380ce00cc30e003b00e303b30e
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc0fcc3f0cff0f30ccf33303cc03f
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 14958267217
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd3cc3f3000c0c30f0c3cf0
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30b3023c0bf02300bc02f334fcdff34302
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33ccfbf3ec0fbc3e0cfb0fe
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfc03ffccccf3f3cf03f
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 14913475257
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc04cf000c0c303cc0c0c
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00cc03f0cfc30203343cd3008f02
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 14913475277
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c3cf03030f3000c0c30f0c3f30
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02cf34fcdc008ccdc3040cdc3343cd
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f308033c0cff020c0b3023c0b0c2
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3f03fc33f00ff03f30ff33f
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 14913475297
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c030430f0cc3c0300c0ccc33330000c03030cc0c0f330
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00803cdc0f34c3cdc3334cccdc0334c0cd033343ccd
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33000fc0c33c30cccc33ccc08f302c0c08c3020cc08c033
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff033f30cfc00ff330fc3c3f300fc0c3fc30fc033f
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 14913475357
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c300c10034cf000c0c303cc0c0c
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0ccc03f0cfccc230083023c08033
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 14913475477
noncomputable def c531tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cf0f3c0f3000c0c30f0c3f30
noncomputable def c531tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd03070c10334ccd
noncomputable def c531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c531tll c531tlr
noncomputable def c531trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcc200ccf02f008302cc0bf02
noncomputable def c531trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3f03fc33f00ff03f30ff33f
noncomputable def c531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c531trl c531trr
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tll_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tll.values = true := by
  decide +kernel
theorem c531tlr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tlr.values = true := by
  decide +kernel
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c531tll c531tlr (by decide +kernel) c531tll_closed c531tlr_closed
theorem c531trl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531trl.values = true := by
  decide +kernel
theorem c531trr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531trr.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c531trl c531trr (by decide +kernel) c531trl_closed c531trr_closed
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 14913475497
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c10c3c330f00c0f03330cccc33030000c03030fc0c3f330
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cdfc008fccd00f3703cd033370ccdc0337c0cd3c337cccd
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc33000fc0c33c30cfcc33ccc0bf302c0c0bc3020cc08f033
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc033fc0cffc33fc30ffcc3ff00fcf03f030fcfc3f
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 14926339217
noncomputable def c533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1f307c01fc040c13cc3f3000c0c30f0c0cf0
noncomputable def c533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcfd0ff73fd03f70fdf0f4f3dfcf4cfd
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c533tll c533tlr
noncomputable def c533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0e3c3bf0efc08cc20c0b3023c08c0e
noncomputable def c533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc3ff0fc33fc3cc03f30cfc33cccf03f
noncomputable def c533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c533trl c533trr
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tll.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tlr.values = true := by
  decide +kernel
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533trl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533trl.values = true := by
  decide +kernel
theorem c533trr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533trr.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c533trl c533trr (by decide +kernel) c533trl_closed c533trr_closed
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 14958339217
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c3c01fc04f3000c0c30f0c3f30
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7f3d30f7c3d3cf40fd
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbf02f0083023c0bcc2
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03ff0cff33f3ccc3f
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 14916747217
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133070f00fc33f0ccc0f3000c303030c00f0
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e3c380330c08f023f040fd3008c0e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 14926347217
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33c00c1c304f3000c0c30f0c3f30
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02f008302cc0b3fd33f7cfd0ff4c02
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333338033c0ccf0e3308c0ef03bf0e
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffc3f0cff03fcccf0f300fcc3f
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 14958347217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0bc020c0bffdf3f4ffd30080fdf3c00c13cc003030c3c30fcc0cfd
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00fff33f3ccc3f00cff3ef3fbc3ef308c3e3cfbc33
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 14913555257
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd0307001cc070c1f033f30f3c3c3000c0c303cc3f0c
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcffcfff0fc03f30fcf3ffc083023c08c023ff7ffdf008033
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 14913555277
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33cf0f030f3000c0c30f0c3f30
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0023008ffd03f4cfdf3f7ffd
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c539tll c539tlr
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcf3ffcfcc3ffccc03ff0ffc3300ccc33c30b3023c0bf02f308f33
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 14913555297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f40cfdcc3f7c0fd0c3f4f0fdfc03033303c3c0f030000c33030fc0c000c1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f3c3fff03fcc0fcf03f030ffc033030cc0302ccff730020cc0bc03f
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 14913555337
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f7f0c3033c0c0307f30f3c3c3000c0c303cc000c
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcffcff30ffc3f3cfcf0200ccc023ff7ffd0c0803f
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 14913555357
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdf0f40c130f40fdf033f30f3c3c3000c0c303cc3f0c
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff3cfff3f30fff3300ffc3f00cff02f308302300bc023c0bc33
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 14913555477
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff40fdfcf00c133f7f30f3c3c3000c0c303cc3c3c
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ff3ffc3f00fcc3f3cfff02f308302300bc023c08033
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 14913555497
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff4f0fdfc3f40cfd3c3c3f03c000c3f0300ccc000c1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0fc0c3f0ccfc0c3300c083302fc0ccf03f
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 14913555537
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304ffcfff3cfcfcf0cfc0ff3ff0f3c03f03cc003030c3c30fcc3c3c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f00fcc3f3cfcf0230083023ff40fd33f7cfdfff4033
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 14923195217
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc91cdd72940000c0ab570011cdd4d5c0047375d570011cdd025c01c737400b80648c80000000c806aeb80008c800000000601cab80008c84bae000e322ae50011cdd
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25c019151aaea8011766755c000151ab5700005464d5c000d51aaea800091a001201924692e5000361200000190c0aae5000050e72aa00024692ea8003932
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947689743106) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x97006caab4d5c08e6aadd570006aabab94001aaad3570006aabad5c001aaac0000c86483000048e520c09a8071766756a0045d9ab5a801176600123245d980000c92ba7
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad5c004af5c0970072bd7ab94004af5d3570012bd7755c004af5dd5a8239abbad6a08e6aeeaea8239abbad5c08e6aac09a8239abb4d6a08e6aec0048e39abb
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016221043371) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329963538278) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6488071002201900018000), (unpackWindows 12 3 5 0xad6aead535ad5d5026b5ab9d5726ae025d57280048000), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947689743106) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016221043371) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329963538278) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 16206243217
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3bf02330b302f0083023c08cc103070c13c040303007c01fc04c02
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcc3f0cfc03f03cf0f3c0fc333c0ccc333c38c0e0c3b30e00cf333
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 16228675217
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc07cf03007c013cc3f3000c0c30f0c0cf0
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd3008ccd0f373cd3c340cdc304cc130370cd
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03e30f833efc08cc20c0b3023c0803e
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3f0cff33fc3cc03fc0ccc33cccf03f
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 16228755217
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04c01f004f013cc3f3000c0c30f0c3cf0
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f3f4ffdfff40fdf307c3dfcf4cfd
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcc20c08f02fc0803e
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fcf3ffcfc03ff0cff33f3ccc3f
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 16238243217
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30803e3c0bc020c0bf02f307f010307c0100c0c013c04c02
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcf300ffc3f3cccc33f0cff3ef0f8f3e00cff33
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 16254251217
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034f010304cc1c3c33f000c3030ccc0c01
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcf3e00cc0f300f8c3e30083023c0833e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 18759843217
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30bc0e0c08f02fc0b0c1300b30100c30010307c02
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc03f30ffc3f3ccff3300ccc33f0cfcf3
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 18772643237
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f020c08f023008cc1f307c02f03000c303033000c3030ccc00c1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00fff33f3ccc3ff0cc03330ccf0ef03830efc38f33
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 18772643337
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30bc0e0c08f02fc080c13008c0c00c000cf033c02
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc03f30ffc3f3ccff3300ccc33f0cfcf3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 18772643377
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc20038f02f008302fc080c10008c0c00c000cf030c02
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ff3cc03ff0ffc333ccc033f03bf0e30cff33
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 18772643457
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc23c0bf02f0080c130083023c04c01f004c3c00c003cf0f3f01
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcf300ffc3f3cccc33f0cff0e303bc0e00cff33
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 18772643537
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00c03f030f0f3c
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0bc020c083c13ff3ffc0304c02
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ff3803330cff0ef30bfc2f03bcce
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03ffccfcf3ffccc3f
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 18772643577
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c033030f033c
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf038cc2f30bf02f0083023c080c2
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfc330ccc0330338ccef338c33
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f33cfcf300ffc3f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 18788659217
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340c1c30400df3c000100c3c30fcc0301
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02ff34002c00bccdcc370cd3334fcd
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cff3e00cf033fc0bcc20c0b3023c0bc3e
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfc03f3ccff33f3cf03f
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 18788667217
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400cdc0337c0cdfc0c000c1000c03030cc0c300c1
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f8f0c2fc308003e0cc0b330200c0b0302f0c0bf302
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc3333ccccff333f30ccfc33fc0f80c33c30cffc33
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0ccff333f3ccfcfc3f030ff0c3ff30fffc3f
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 18788675217
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337cf000c3c30fcc00c1
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf308f02fc08302ff34c02f00b302
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fcccc33fcf8033c0cfc33
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcffc3f00ff03f30ff33f
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 18788699217
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16d6b59419cd2dad65ce734b6b59400052dad6506723a5b59739c8e96d6500334b6b59739c8074b4dce66000e8b419c8074b4d00016d688040000000180ccd6000060000000032010001ad6880400c8e96d65
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3399800375200120192068004eb4481a06676d6984b399800058e0666000d848199eb5a61200000190c0819ceb5ad65ce73ad6b5940006b5ad6506736d6b59739cdb5ad650033ad6b5940006b44302
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3451235685) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339cd2da9bbce7201d26ef39c8e969bb0673ad6a6cc19c80039b306736d6a6cf39c80039bb0000324329c0000c864830001a21920f399db5a76ace663a59dab399d2da76ace67ad69da80006890ca7
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339ceb4eccfce736d3b33c19ceb4eccfce734b3b33f39c8e8eccf06734b3b33c19cdb4eccfce7201bb33c00ceb4cccf067201bb33c00ceb449c3ce73ad6a6ec00c80649c3003201b333c19c8e8eccf
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546799253947) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545898633050) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6b5ab6b54b6874b0074d68801900018000), (unpackWindows 5 3 5 0x6739067200673998000), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3451235685) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546799253947) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545898633050) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 18788715217
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30803020cc08f0cd000c3f03000307f0cd
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfff0f3030cc33333c3cc0c3f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 18788739217
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cf000c3c30fcc3c01
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c02f008ffdfcf4cfdf3f7ffd
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff3e00cfc3efc0bcc230f8f3e
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f3ccff33f3ccc3f
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 18788747217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc333f0cccff03e030ccf0f30cc0bf0fd00c0800c1000c3f0303c3f4f0c2
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 18788755217
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0bf02f00bffd3008302f3f40c133f7f3000c3c30f3c0ffd
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcffcfff0fc03f30fcf3ffccfc333ccc033f0fbf3e30cfcf3
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 18788795217
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03efc0cc03020cc08f0c23c3f7f0fd000c3f03000307f002
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0fffc3fc33fffc0fc0c3f0ccccf0f33c0fc333f
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 18791843217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbf020c08f02f30bcc1300bf0100c3c010307c02
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fcc3ff0fcf33fcccc33fcf8033f0cfcf3
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 18804643237
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc333030ccc300cc0fc000c00c033003c300c
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c083c1cf04c02ff300c10f333cc3f330c1
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330cfcfefff8033ff0bc3e3c0bf02f30bf3e
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3fffcc03f3ccff33f3cf03f
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 18804643337
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc08f02300bccc0307c02fc3030c3c30c0c00c000cf030ccc
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcf300ffc3f3cccc33f0cff3ef30bc3e00cff33
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 18804643377
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c00f00333ccc
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcc2ff08f02300bc020c0bf02
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c571tll c571tlr
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfc03ff3cfff330fcf3330cfc33fff8f3efcfbcfe00cff33
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 18804643537
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0bf02f308302300bc023c080c13ff3ffcf3f00300fc0cfc0ff03c1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00ffcf3ffccc3f3cccc33f0cfffefcfbcfe00cff33
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 18804643577
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f08fc2ff08cc20c08f02fc0bcc2
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf33fff8033f3f83fe3ff8c33
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3ccff3ffccc3f
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 25156643217
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf073f00304cc103c30f000c3030ccc03f0
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3803303ccc0e30083023c0830e
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 25159843217
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcf0e3c08c0e00cf0c1300b30100c30010304302
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 25188699217
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00040c10c37cf000c3c30fcc3ff0
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf803303ccf020008c020c08c3e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 25188707217
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff00304ccd33c3cf000c3c30fcc0ff0
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf803303ccc3e30083023c0833e
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 25188715217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340c13337cf000c3c30fcc3ff0
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcf3e0c08f0230f8033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 25188739217
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf307c3dfcf7c01fc07f3000c3c30f3c00c1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcf3efcf80333c08c3efff4c020c0bc3e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 25188779217
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f7cf000c3c30fcc3ff0
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03303ccc3e30083023c08f3e
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 25191843217
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcf3e3c08c3e00cfcc1300bf0100c3c010304302
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 2183843217
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32014d62000f8a409d006e9d8027436ba76009d35ae9d8ac5401b5ae2b150dad6b800000000602b150000180ac54000dae2b1535ad6b8
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x30d74ddc535c0dad7714d70d6b5dc400c0dd37710012d74f9a535c00037714d6236b78a5358b5ade290012374f9a535c006d771
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329427045929) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1375920c09ab5aeb620000e9bad880000c86483026ad6f311809a806eb620000e9f309809a807cc46026a36f311809a8daeb62
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12e9bab6d358b5ae54f0012375b55c004b5d6d57026ad74e2ed358806e54f026a000e24c0048064a9b026a374e2ed3588dae54f
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329426597135) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6ba6374dd3735ae1b5c01b9ad68dad00da01900018000), (unpackWindows 4 3 5 0x26a9ac40048000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329427045929) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329426597135) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 2187043217
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e00c08c0c2f0308f0c1000c3c03000307f0c1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0f3fc3ccf333fcc380c330cccff333
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 2190243217
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0b30c13c307f0c10030700c1000c0c030f00c030c1
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc38330eccc38f30ec0c38c30e30c0bc30200c3bc30e
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccffc330cccf33330f0cf3c33c30cccc33f30ccfc33
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ffc3cc300fcc03fc0f3003cf00f3303ccf0f3
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
