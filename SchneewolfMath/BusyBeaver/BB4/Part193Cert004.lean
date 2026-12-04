import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c498M : Machine 4 := unpackMachine4 206615277
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad68e57754cb5a395dd515050072ba001da395dd50ed68e577543b9401cae81ae50072ba0000000006014838000180000e000dc532e50072ba0
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72a0395eaa5ad70e57aa9cb5c395eaa55970e57aa98290000e4740770e57aa972b2395dd5000000032817290000e474ed70e57aa9
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483523585876) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1596caf56ba72b32bd5ae8ed6caf56ba6b5b2bd5aeb2d6caf56ba72a00001438003caf56ba82900000e08000006538201dc0001438076caf56ba
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb94000e12cee500004035414000100dae5000384b6b5c01c957b2d7007255e6b952bd730b2e54af5cc23b5c01c9579597007255e
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023622995138) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1968168764290) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cae01c80018000), (unpackWindows 20 3 5 0x72b2e54159765ae6b5c76b80772b2dcb5ad6b4ed680ed54159729ae51dca8290e5200038000), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483523585876) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023622995138) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1968168764290) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 206639277
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c0030c0f3033fcbff2c3c83f2cfcb00e
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 206655277
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f200cb0320fc8ff2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 206671277
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000fff20fcb3f23fcb00e
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 206711277
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcb00ecfc80320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 270567277
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff203c70f100c0cccf3303f2
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 4238567277
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33ffce000c0cf0f3b3ceffc800ec038fce
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 5518567277
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c003003c0cfcf38fceffcb00e0f3bfce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 8078567277
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10f33000f10c3c4c330000c0c03000cc030cc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfc030f0cc30033c03ce00fc8c00e30c3b0003
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 11918567277
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0303c0c0f00033303803cec300c03f2003c430f1330c00030300c00c300c330c00e
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 20878567277
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff10cfc40ff1003c433cc0ff3030f133fc0c3f003fc0c0f0000c0c03000fc030cc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc0ffc0fffc03ff003f003fc03ff33f38c3ce03f38c0ce03fc8c00e00f3b0003
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 22158567277
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23fc7ff10fc4cf1f3c73f103c4fccff30ccc00c3030f3330f1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc00300ff0ff3f383cecf3b00e3fcbff2c33bfce
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23438567277
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff3800303ff3ceffcb00e0f38fce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 24718567277
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10f33000f10c3c4cf30000c0c03003cc030cc
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00f0f03c3003fc03ce00fc8c00e33c3b0003
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 462575277
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40cd00c703103c7c0c333000c00c0c303033ccc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038003cfc8ff2ffc8cf2f3c80f200cb032c3c83f2
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 462583277
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cdc0c40f1c3c4cccf330c0c00c0c30f030031
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 462591277
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc0c40f1c3c4cccf330c0c00c0c30f030031
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000cff2ffc800ef3c83f203cb0f233cb3f2
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 462615277
noncomputable def c515tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xefd3e45232f800050c000e000e4500038f4f9148cbe0000602aaa800050c00000000602aa38000180fa8e0000603eaa800050c
noncomputable def c515tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaa807a53cfaaba7e9ea018ae9fa7a88cbfa7e9ea232f807a7a8aaaa01e9ea3eaa807a7a8062a01e9ea2aaae9fa7a8
noncomputable def c515tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111127580) c515tlll c515tllr
noncomputable def c515tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e200225d0078807a7c801e3a7e9f2000069fa7e0faaba7e94f018ae9fa53c062a01e94f232f807a53caaaba7e94f232fe9fa53c
noncomputable def c515tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7969f6eb197d4000f4740790008eb101e401dbac55550003d1d01e3a7da5d000000032810000fd3ca071550003d1d
noncomputable def c515tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346958196) c515tlrl c515tlrr
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4306376303932) c515tll c515tlr
noncomputable def c515trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c64000f5f71553f4fd5597d4fd3f55400c3f4fd5597d43d3f55400c0f4fd55000efd3f5155550f4fd55c5543d3f5555553f4fd55
noncomputable def c515trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7969fa63e01e40001838f190000fa201e401e98f800000653823c64fd3f5f5555000038297d40000e0800069e5382
noncomputable def c515trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037519093117) c515trll c515trlr
noncomputable def c515trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5543d3ebab1550003aea97d4000eba95550f4faea3c643d3ff68f193f4ffda000e3b76328003bedd8ca3c64000ff695550003aea
noncomputable def c515trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf263f4fb6b3c98000100cf260003b6b3c983d3edae5f53f4faea00303d3eba95553f4faeac554fd3eba800c3f4faea
noncomputable def c515trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2608403380970) c515trrl c515trrr
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940693706) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955579717) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x69fa00f5a7d803b3f4f1e9e00200018000), (unpackWindows 13 3 5 0x465f00300c57eaad5553c6403c8078cbeac554aaa80038000), c515t⟩
theorem c515tlll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlll.values = true := by
  decide +kernel
theorem c515tllr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tllr.values = true := by
  decide +kernel
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111127580) c515tlll c515tllr (by decide +kernel) c515tlll_closed c515tllr_closed
theorem c515tlrl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlrl.values = true := by
  decide +kernel
theorem c515tlrr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlrr.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346958196) c515tlrl c515tlrr (by decide +kernel) c515tlrl_closed c515tlrr_closed
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4306376303932) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trll.values = true := by
  decide +kernel
theorem c515trlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trlr.values = true := by
  decide +kernel
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037519093117) c515trll c515trlr (by decide +kernel) c515trll_closed c515trlr_closed
theorem c515trrl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trrl.values = true := by
  decide +kernel
theorem c515trrr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trrr.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2608403380970) c515trrl c515trrr (by decide +kernel) c515trrl_closed c515trrr_closed
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940693706) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955579717) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 462655277
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f4031c0c40f1f030ccc00c0c303033ccc
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 462711277
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f4031c0c40f1f030ccc00c0c303033ccc
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 526575277
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c4ccc00c0c300033ccc
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f200cb0320fc8ff2
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 526583277
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffcb00ec3c83f200cb03203cb3f2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 526591277
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ccc00c0c3033300f1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ec038ff2c0c83f2cfcbff2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 526615277
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4c0cd0f3333ff00c33000f1cf3c03f30cc3c00330000c330300ccc333f0
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0f0fc3c030ccf0ec000f0cc330038cf3200fc8c03230f34cfcd30cc8c30e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 526631277
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c33000f13033433f0000c330303c3c03ff0
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc303c3b000300f0c03f2300c8333203cc8c00e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 526639277
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c8c3cd33f34c0cd0f33000f1033373ff0cf3c333f00fcc00030cc0c03330cc3c030cc
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f0f0cc3c0f0c3f030cc0c0f03c030f000330c38cf0e30038c33233cc803f2030380303
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 526655277
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f200cb0320fc8ff2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 526671277
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f00e303bc0ecfc8ff230cbc320fcbff2
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 526711277
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f2c0c83f23fcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 526719277
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff400f1303f43ff0000c330300cfc030cc
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03c30cf0c0f0e03cc803f23003b0003
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 1870567277
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc000cc0030c00c03f2000c030cc003c4c00e
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 5710567277
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc03000f003300c00f
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 8270567277
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc000cc0030c00c03f2000c030cc003c4c00e
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 12110567277
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc03000f003300c00f
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 15950567277
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcb00e0fcb3f23fcbc3103c7ccc00c0ccc30c70f1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03f000f003c338ccef338c03
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 18510567277
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03000f003300c03f
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 21070567277
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f203fc43ff100fc43fcc003c433f10c3300ff033fc0c0f0000c000f030fc033cc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc0ffc0fffc03fc003fc00fc03ff3000ccfcec000cc3ce30038c0ce03f383003
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 22350567277
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc000cc0030c00c03f2000c030cc003c4c00e
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 24910567277
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f10fcb3f23f33fcc00c0cccf3300f1
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303000f003cc3b0cecf38c03
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fffc300ff03f0f0f3c3c30ccc3f30cfc3
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffccfcf3ffcfccff
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 718575277
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 718583277
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 718591277
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00e3fc83f2cfcbff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 718655277
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 718671277
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0e00cfff2cfc8ff2c03b0fdc3c40fdf33003030c0ccc03c43f2
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 718711277
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0380333fc83f2cfcbff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 718719277
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc0333fcbff2c0383f3
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 2062567277
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc338033c038ff2ffc80ce0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 5902567277
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc338033c038ff2ffc80ce0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 8462567277
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c403f2003c700f1303c4f0ccfc33030cc000c30030cc3303031
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00cc000ff003800cec0338f3f2fcfc833f230fcbc3f2ccfc8c00e
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 12302567277
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cc0ceffcb00ec33b3f2c3c43f230c40303333ccc03c4ff2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 16142567277
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc338033c038ff2ffc80ce0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 18702567277
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0cccf3300f1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00ccc3300fcccec0380cec33bcce
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 22542567277
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc338033c038ff2ffc80ce0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 846575277
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffcb00e30c83f23337ccd00cb3f2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 846583277
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033cfc8ff2ffc80f2c3cb0323337ccd30c83f2
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 846591277
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffcb00ecfc8c320fc8ff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 846631277
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf334c32f3300f100c3c3033330f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0e00cf0330c3b30effcb00e3038f0e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 846655277
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffcb00e30c83f233f7cfdc0cb3f2
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 846671277
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7ccc00c3c3033300f1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cfff20fcb3f23fcb00e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 910567277
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cf00e3fcbff200cf0f10fcbccc00c0ccc03c73f2
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 2318567277
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ccfcf3033cc0c33330ccccf33c0f00033300f0000c000f0303c300cc
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f2f0fc803f23cfc7f3f1c0fcbc3f10cfc703f1c03c403f130fc733f1
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcec3f38c0ce00038c00ef033b3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cfc003c03cfc0f3fffce000cf3fcef3f383fce3ff3b0033
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 6158567277
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43f2cfc70f10fc4ff1ff33ccc3f330f000c00f033300f1
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c033003f0cf3f383cecf3b00e3fcbff2c33bfce
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 8718567277
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f10f33000f1033c4cff0000c00f30303c030cc
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfc0fcf0ff300f3c0fce00fc8c00e33c3b0033
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 9998567277
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318a73496c000e9cd25b0078a73496c3c629cd25b0f2f800956400000000600003800391401e400272c232f8009564
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538201e49cd3764f192734dd98c649cd376400381397c90000000ca04f2f81397a98cbe04e5ea40002734dd9
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2608387366128) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf190139fd23c639a6e32a318e69b8ca01e404e7f48003e69b8ca01e40001838000272fb1e97d40003898078e69b8ca
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8cac04e68fc00b0139a3f3cac04e68fcf26000048301e49cbedf8f19272fb7e8c649cbedfbeae0000483
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411893858258) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107590530) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1394e6800240018000), (unpackWindows 11 3 5 0x1197cf2fc6323c6403ca3189e3101e32fa80038000), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2608387366128) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411893858258) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107590530) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 15118567277
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc00e03f3b0033003c433f1000c0c0f00c33003f2
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 18958567277
noncomputable def c563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc3f33fcc03330cc00c00f0c3c0ccc
noncomputable def c563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xecfc8ff2ffcbff10fc73f13fc43f2
noncomputable def c563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c563tll c563tlr
noncomputable def c563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc33f0ccfcec3383cecf3bfce
noncomputable def c563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c563trl c563trr
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tll_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tll.values = true := by
  decide +kernel
theorem c563tlr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tlr.values = true := by
  decide +kernel
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c563tll c563tlr (by decide +kernel) c563tll_closed c563tlr_closed
theorem c563trl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trl.values = true := by
  decide +kernel
theorem c563trr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trr.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c563trl c563trr (by decide +kernel) c563trl_closed c563trr_closed
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 21518567277
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff100fc833f10ff3000f103fc4cff00c330c3f0000c0c0f003fc033cc
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffccfcec00ccc3ce30038c0ce03f3b003f
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 22798567277
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43f2cfc70f10fc4ff1ff33ccc3f330f000c00f033300f1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03300ff0ff3f383cecf3b00e3fcbff2c33bfce
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1102567277
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cf3f23fcbff203c70f100c0cccf3303f2
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 1166575277
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3030ccc00c0c300033ccc
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1166583277
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1166591277
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334ccc00c0c303033ccc
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc800ec03b3f203cb0f20fc8ff2
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1166615277
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf1cc3303ccccf3333330cc0300330000c330300ccc030cc
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3c33ccc00e30c3b0033303c803f203334cccd300c8c3f2
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1166655277
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff2c03b3f203cb0f20fc8ff2
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1166671277
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fdf030ccc00c0c303033ccc
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfff2c038c0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1166711277
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff2c03b3f203cb0f20fc8ff2
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 2510567277
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fcfc00ccc0f30cfcc03f23003803cc000c030cc003c400ce
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 5070567277
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94a520c0080133a363b94000120e96a000048300000194e08077000050e0000000060000380037140000000ca0614b0000a26
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x42804cf36c10a0009b4f852c002674c00826799d301dc00266ac00381336bb00013ca520c0006679483000099b607c0004f33cc3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106075267) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x333ca6799e6604ce794e5294a5200240018000), (unpackWindows 6 3 5 0x214b0214002003b80038000), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106075267) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 6350567277
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b3ceffcb3f23fcb00ec3c7fcc03c7ccc00c0ccc3f303f2
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f303cf0f3cfcc00f
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 8910567277
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300380cf100fc83ccc000c00f300c33000f1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3ccff30ffcc33f3c00ccc0f3c0fcf0ff3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 12750567277
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f10fcb3f23f33fcc00c0cccf3300f1
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033cc3b0cecf38c33
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fff3003f00f0fcf3f3c3cccf3f3ccff3
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcc3cf0ffc3cccf
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 19150567277
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c4fcc00c0cccf333fcc
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cf0ce3fcbff2c03b3ce
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c579tll c579tlr
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3f00fcc3f3fcf0f30fcf3f3ffcc0ff
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 21710567277
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff203fc400f10cfc43ff10cf30cff00c330c3f0000c0c0f003fc03fcc
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ffc00ff00ffc0fff0033303cc0fce30338c3ce33f3833f3
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 24270567277
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32816b5a9bbf930fca8009e6c6f2a00279b0076a6efe4c000000006000038003814000e9bbf930ed6a6efe4c
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b7804eeb89ade0137c3e01f804eeb8807e0137c3e000177cce08078000050ee5780003098ede0137c3e
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e00026eaebcc000048300009bbe67dad6ddf36f2000f77cdbc8076ddf36f23b5b77cdbc8f050000483
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f2a04ddfcf95e0009be33f2a04ddfccfcc0009ddf01f89bbe75cede26ef9d76b789bbe75dbcc0009ddf
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940799939) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1846300359394) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1374dde00240018000), (unpackWindows 12 3 5 0xe578d6f0ede00fc6f2a7e5407835ad3b5a03b40038000), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940799939) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1846300359394) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 25550567277
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ec338ff20fcb3f2ffcbfcc03c7ccc00c0ccc3f330f1
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff00fc0ffcfff3f33fcf0f300cc0f30fcfff3
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 2580999277
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cff2ffcb00ec3c83f2f33703203cb3f2
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 15380999277
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c313cc40f13cc0ccc00c0c300cc0fcc
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3cecf3803fcc380ce03343f2c03b0ce
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 85039277
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f0cecf3b00e03343f2cc380f13330fcc03c003030c0f300fc03f1
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 149039277
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3f2c0380f100c0c3033300cd
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 213039277
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33430cc003c4300c000c03030cc0c3300c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c03030cc0c03f2300c800f2303c8c00e
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 405039277
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030fcb00ecc380f100c0c3033300cd
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 469039277
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0cccc33f30cc3c03c30000c03030cc0c33c30
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d000c40c31003c430cccffc0300c0f0303ccc
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2330c8c33233cc8cfcd30334cccd30f34c032
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c03030cc0ccf0e30038cc0e30c380003
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 533039277
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e0c0c0320fcb00e33300f100c0c303cc00cd
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 597039277
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f00ecc3800303c40cd00c0c3033303f2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 725039277
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0cecf3b00e0f343f2cc380f13330fcc33c003030c0f303fc00cd
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 789039277
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c4f3000c0c300cc0ccc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3cecf3b30e03343f2c03b0ce
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 853039277
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33430cc003c4f00c000c03030cc0c3f00c
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccc03333cccc03f2f00c830f2fc3c8c00e
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1045039277
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c33b3cec0380cd0fcb30e03c4ccc3f30f3000c0c3003c03f1
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1109039277
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330fcb00ecc380f100c0c3033300cd
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 1173039277
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc33ff0cc3c03f30cfcc33cf00ccc33c3000cc33030000c030300f0c33330
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c400cdcff333cccccf3000f1cc3333f0c0c333330ccf030330c0fc303ccc
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2333c8c0f2033c803f230cc8c032330c8c3cd03334cccd33f34cf32
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccc333333f380333ccccc0cce33338cf0e33038c30e30338c3ce
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1237039277
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3c33b00ecc3b3ce0334fcc03c4f3000c0c3033303f2
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 2581079277
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703103c70f1f030ccc00c0c30f0c3ccc
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cff2ffcb00ef3c83f2f3f703233cb3f2
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 15381079277
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c40fdf0c4cccf3300f13c3030ccc33c3000c0c303033f0c
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f333bff2c03bccecfcb0f20fcb03233f7cfd03c8ff2
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 85119277
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f2003b00e33300f100c0c3003300fd
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 149119277
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3f2c0380f100c0c3033300fd
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 213119277
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0c3f2c03b30e33300f100c0c300cc00fd
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 405119277
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383c3cc383f2c03b0ce03c4ccc3f3033000c0c303cc00fd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
