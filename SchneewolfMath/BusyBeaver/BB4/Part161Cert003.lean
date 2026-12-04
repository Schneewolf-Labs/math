import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part161
noncomputable def c497M : Machine 4 := unpackMachine4 11651133077
noncomputable def c497tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280039b50000000ca04002800068ddef60002e74059800058c000000006000568000180deee00006037b9800058c
noncomputable def c497tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc6f7484370400c5210dc1063748437071bdc210dc1def6001f6e400c4210dc1063708437077bdc210dc1
noncomputable def c497tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1219099655609) c497tlll c497tllr
noncomputable def c497tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef6775370418d9dd4dc1c6f677537077bdba90dc10030ea4370418dba90dc1c6f6ea437040041dd4dc1
noncomputable def c497tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xea4100cb358000382dcd60000e0b1bd80039ddc6f603bb7477bd80eedd146f6000e7777bd80039dd
noncomputable def c497tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37984595409) c497tlrl c497tlrr
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830525791681) c497tll c497tlr
noncomputable def c497trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4210c6346f603ba93f1bd80eea4fdef603ba93f7b9800772f0001084308c0005210c230166001dcbc00280eea4f
noncomputable def c497trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1148421bf1bdc21086fdef708421bc18dc21086f001108421bc00c421086f023708421bd1bdc21086f
noncomputable def c497trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86051939) c497trll c497trlr
noncomputable def c497trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x236ea421bc0043a9086f0030ea421bf1bdd21086f023748421bc18dd21086f46f748421bf7bdd21086f
noncomputable def c497trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef677521bd1bd9dd486fc6f677521bc08d9dd486f46f6ea421bf1bdba9086fdef6ea421bc18d9dd486f
noncomputable def c497trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106764503151) c497trrl c497trrr
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3307276399) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31279127) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7751d485210842003b80038000), (unpackWindows 11 3 5 0x1bdef1bda37b0636046c00c6f73016600200028000), c497t⟩
theorem c497tlll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlll.values = true := by
  decide +kernel
theorem c497tllr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tllr.values = true := by
  decide +kernel
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1219099655609) c497tlll c497tllr (by decide +kernel) c497tlll_closed c497tllr_closed
theorem c497tlrl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlrl.values = true := by
  decide +kernel
theorem c497tlrr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlrr.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37984595409) c497tlrl c497tlrr (by decide +kernel) c497tlrl_closed c497tlrr_closed
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830525791681) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trll.values = true := by
  decide +kernel
theorem c497trlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trlr.values = true := by
  decide +kernel
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86051939) c497trll c497trlr (by decide +kernel) c497trll_closed c497trlr_closed
theorem c497trrl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trrl.values = true := by
  decide +kernel
theorem c497trrr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trrr.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106764503151) c497trrl c497trrr (by decide +kernel) c497trrl_closed c497trrr_closed
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3307276399) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31279127) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 11907133077
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0320c3f43cfd0c0f4ff3c003c43c3d3f0f0ff303c0f0fc30000c0f0303ccc0f33c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c330f0fc3cfccf0000ff3f2fffcbf0f2fcccbff32ff3c80c0f
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 11971133077
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdef6001f6e400280039b5cef6001f6e4002d210ca1def60002e74002c210ca1000aea4328400052082810000000ca040004208281016600016300000000180015a00006037bb8000180dee60001630002800068d
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd9dd4dc12e7677537073bd9dd4dc1def6ea43704b9dba90dc1cef6ea4370405c9dd4dc1def74843704b9dd210dc1cef748437077bdc210dc12e7708437073bdc210dc10173484370405cba90dc1
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24899554753) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb084219f3bd80eea4fdef603ba93f7b9800772f0000775205c059800772f000a03ba93c0003a90403dcd60000e080004210403def6000e7773bd80eedd1def603bb7473bd80039dd2cd60000e080004210817
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd9dd486f2e7677521bf3bd9dd486fcef6ea421bc05cba9086f2e76ea421bf7bdba9086fcef748421bc05cd21086f2e7748421bf3bdc21086f017308421bcb9dc21086fdef708421bf7bdd21086f
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757139559) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798193806801) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7751d485210842003b80038000), (unpackWindows 8 3 5 0xdef79decb9d80b9dee602cc0028000), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24899554753) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757139559) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798193806801) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 12035133077
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0f03c3f0f0f330000c0f0303f0c0ff30
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c80032fc0c830fd003c4303d0f0f43cfd
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c500tll c500tlr
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0303c330f3c33c00c3fffc80003ff3cbf332ffccbf0f2fcfc80cc3
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 12227133077
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c3f0f0303c0fcc0ff303c0f0fc300ccc0f030000c030300f0c0f330
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0323f0c83cfd0c3f40cfd3c0c8303d0f0f4ff3c3ccf03f3c003c400fd
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff2000cff3f2ff3c8f3f23ffc8f0f2fc3c8ff323cccbf332ffcc8fcf2
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3c33cf0f33cfccf3cf3c3f0f0c33c330f0303c030f03c3cf0cf
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 12291133077
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4ef708437077bdc210dc1def6001f6e400280039b54ef6001f6e409dc210dc1000a0001a377b9800058c0000000ca077bb8000180000000006000568000180016600016337bd8000b9d
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x37bd80039dd001308437877bd80eedd1def6775370409d80eedd14ef6000e7777bdba90dc10012775370409dba90dc14ef748437077bdd210dc14ef6ea437053bd9dd4dc1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42364636609) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x37bd80eea4f001308421bc00280eea4f0166001dcbf7b9800772f4ef603ba93c0001dd48170001084309c0003a904832cd60000e0b73580003820001086120c0005210c27
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13bd9dd486fdef677521bf7bdba9086f0276ea421bd3bdba9086f027677521bd3bdd21086fdef748421bc004d21086f4ef708421bf7bdc21086f027748421bc004ba9086f
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42347858031) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1294011873) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7751d485210842003b80038000), (unpackWindows 8 3 5 0xdef69dec09def73016600240028000), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42364636609) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42347858031) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1294011873) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 12547133077
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f43c3d0c3f403f13fcf000f10c0f4fc3c003c0f03c3ccc000303c0c0fc303fcc0f33c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf0fc3c0c0f0cc3cf0cffffcbfcf2fcfcbff32ff0cbf332fc3c80033
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 12611133077
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0320c3f43cfd0c0f4ff3c003c43c3d3f0f0ff303c0f0fc30000c0f0303ccc0f33c
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c330f0fc3cfccf000cff3f2fffcbf0f2fcccbff32ff3c80c0f
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 12675133077
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0f03c3f0f0f330000c0f0303f0c0ff30
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccbf032ff0c830fd003c4303d0f0f43cfd
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c505tll c505tlr
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0303c330f3c33c03f3fffc80033fcfc800f2fc3cbfcf203fc80ff3
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 23046333077
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf1f0f00fc00c3030f0c30fc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cff30383ce33f7cfdf0cb3ce
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 23049533077
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7c3c00c3c3030f00f1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef3f7c320f38fce
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 23065533077
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4cf13fc43313ff3ffc03c4cfcffc3c3cf3c0030f0c0cf03fc3cfc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffce33fc3cef03bcce3f3bffd0ff4ffd33f433d3cf7f3df3f7c32
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 23078333077
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0cbc3e3ff8cfd03c4c3d33f0030f0c3c3cf3f3cfd
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23081533077
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0c83fefff8c3d33f7c3c00c3c3003c7cfd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 23084733077
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33fbcfe3ffbc3233f7cfd03c4030f0c3c3c30f7c3e
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 23087933077
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0c83fefff8c3d33f7c3c00c3c3003c7cfd
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 23094333077
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0f8cfef3f4ffdf0cbcfe
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 23097533077
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e0ff4ffdfff7cfe
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 24835133077
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0fff03f0c0f320330cf0fffc0c8303d0c3f4f03c000c0f030003c40332
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 25475133077
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f20fcfcfff3f4c3d33f7c3c00c3c3003c7c32
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 1284733177
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333830f30f4cfd330bc3c03c40f000c3c30c0f03f1
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 2564733177
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfd3308ccef0f00f100c3c30c0f0c3d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 7684733177
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f3c3cccf3f3cf3c3ff000c3c30fcc303c
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0c3ccc23f08cce3cf4cfdfff00f130f4ffd
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 8964733177
noncomputable def c520tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfe69a5ad673f9a2f4b59cfe68002d673f9a016b59cfe68b5ad673f99800038c01680001673f96800018000000000600054800018001660000e33f9a000059c
noncomputable def c520tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3f9a2d6b5acfe5ba5ad6b3f96816b5acfe6805ad6b3f96ad6b5acfe6800016b3f96800b5ac0168b5e967005a697a59cfe5a00016b3f9a000b5ac
noncomputable def c520tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24160740764) c520tlll c520tllr
noncomputable def c520tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15fa5ebb03f99800b3dcfe69a5e96b0057817aec0015eb5ebb03f96ad7a5acfe68b5e96b3f96817a5acfe5abd2d6b3f9a2f4b5acfe6805e96b3f96e97a5ac
noncomputable def c520tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59ad7a3f40167a5e8fd3f96e96bbe8fe5abd2efa0059817a3f4fe5a002efa3f96816bbe8fe66b5acf73f99e96b3dcfe66bd2cf73f96ad6bbe8
noncomputable def c520tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4370533364700) c520tlrl c520tlrr
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4370776634796) c520tll c520tlr
noncomputable def c520trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ff2b5e9ab4bfce97a6ad2ff3a5adab4bfcaf4b6ad2ff205e9ab4bfc800b6ad2ff205adab400280039a50000bd40a04002800048d2ff20001ab4bfcad6b6ad
noncomputable def c520trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5fad6bce9017fa5af3a4002e97afc1017e002f3a405f816bce9000abd766f4002817afc12ff205de6d4bfcad779b52ff3a5de6d4002ad7afc1
noncomputable def c520trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 823694211509) c520trll c520trlr
noncomputable def c520trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ff3a59e938002af47a4e2ff2001e938bfc8167a4e2ff2b59e938bfce96ba362ff2bd2e8d8bfc816ba36000abd41ff4bfc800ba362ff2b5ae8d80028007a4e
noncomputable def c520trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5fad7a867017fa5ea19c000017a8170001a5ea05c05f817a8672ff3a5af548002af4bd522ff2002f548bfc816bd522ff2b5af548bfcaf4bd52
noncomputable def c520trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671137106) c520trrl c520trrr
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25685179625) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x697a5af405e97a5e96b5ad605ac0058000), (unpackWindows 4 3 5 0x17e5fe40028000), c520t⟩
theorem c520tlll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlll.values = true := by
  decide +kernel
theorem c520tllr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tllr.values = true := by
  decide +kernel
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24160740764) c520tlll c520tllr (by decide +kernel) c520tlll_closed c520tllr_closed
theorem c520tlrl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlrl.values = true := by
  decide +kernel
theorem c520tlrr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlrr.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4370533364700) c520tlrl c520tlrr (by decide +kernel) c520tlrl_closed c520tlrr_closed
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4370776634796) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trll.values = true := by
  decide +kernel
theorem c520trlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trlr.values = true := by
  decide +kernel
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 823694211509) c520trll c520trlr (by decide +kernel) c520trll_closed c520trlr_closed
theorem c520trrl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trrl.values = true := by
  decide +kernel
theorem c520trrr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trrr.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671137106) c520trrl c520trrr (by decide +kernel) c520trrl_closed c520trrr_closed
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25685179625) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 15364733177
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3c00c3c30c0f00f1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcccef3f4cc2f30bcce
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 16644733177
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccfd3308ccef0f00f100c3c30c0f0c3d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 20484733177
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f3cfcf0f333cfcf3cf0ffc3f3000c3c3003c303c
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3833f3308fc23338f3d33f43f1fff00f130f4ffd
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 21764733177
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f3c3cccf3f3cf3c3ff000c3c30fcc303c
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cfccc23f08cce3cf4cfdfff00f130f4ffd
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 7686333177
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f3cfcf0f333cfcf3cf0ffc033000c3c30fcc303c
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0f3ccf23fc8cce3cf4cfdfff00f130f4ffd
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 15366333177
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd33c8ccef0f00f100c3c30c0f0c3d
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 16646333177
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd33c8ccef0f00f100c3c30c0f0c3d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 20486333177
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcc3f3cfccff303c00c3c300fc3c3c
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc8cce3f38ffd0fc4c3d33f4cf2
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 21766333177
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f33fcfff3c3c00c3c30c0f30fc
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccce3f38cf230f4cfd3ff4ff2
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1034333177
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc70f000c3c3003c3c3c
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c038ccef33bcfdffc4c3d33f4002
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 395133177
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dc3c4cf1f3c4c3cf0f0c3000c3030f0c00f1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003c338ccef33800ec03bcfdc3f4cfd00080ce
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1035133177
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3cf0f0f30f000c3c3003c0cf0
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ff130f73f103c70f10fc4ff1
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33800ec03bffd0ff73fd3ff4002
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffce00cf3ce333bcce0f38fce
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 396733177
noncomputable def c533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc0c3cf0f0f30fcc033000c3c30ccc3cf0
noncomputable def c533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7c3d3cf7f3d33c7cf1fff00f1c3c4c3d
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c533tll c533tlr
noncomputable def c533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc383f2003b00e00c8332f3f4ffdfff40f2
noncomputable def c533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0ffce030f0c30f3b3cec338ccef338fce
noncomputable def c533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c533trl c533trr
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tll.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tlr.values = true := by
  decide +kernel
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533trl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533trl.values = true := by
  decide +kernel
theorem c533trr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533trr.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c533trl c533trr (by decide +kernel) c533trl_closed c533trr_closed
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 1036733177
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3c33f33f000c3c300fc0ff0
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4ff1ffc43f1fff00f1c3c73f1
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce00c800ec038ffdf3f43fdcff7ffd
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cffce03cf3ce333bcce0f38fce
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 3855453177
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc70f000c3c3003c3c3c
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef33bcfdffc4c3d33f4032
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 3855773177
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bc9ce080006779382b52c0000e080001ce73820001939ce08002800058d000a000e2b4058800048c0000000060005580001800000000ca04b260000382
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x590000627001c03eed9c0071f79dda03ac001e9b9d6a0000b1f000a03ef3280eb00fbcd20164001f6c80006f3bcba000a0026519d6a0007dda
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33003286) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6f3b01f79de4fbcef27c9ce739c0038000), (unpackWindows 6 3 5 0xeb3ad4016400380028000), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33003286) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 16655453177
noncomputable def c537tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19960007ee4a3d87eefb90055f771b9c0168001faf005a6fbbebc016600012300001fbb8940000000060005580001800001b89c6000006fbb894
noncomputable def c537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7771382000bb8de8b800280039ad2d1e0000e0b2cc80003820001138ca04002800058da3d9beefb919966fbbee40000000ca04002ee2758d
noncomputable def c537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758285512420) c537tll c537tlr
noncomputable def c537trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ecc8007676cb32001d9d80028009a4e000a03f7748002f77ddd2cb33ddf76c8b479fbb646cb3203f76c8b47f77ddb27b33ddf76c8b47efbb646
noncomputable def c537trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6659ddf73be8f600fdcef665803f73be8f6777dcef6658000327c05a00007a7cb327eed9d9eccefbb676cb33beed9d805a77717df
noncomputable def c537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116512626294) c537trl c537trr
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116480392626) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xeefa03f77dd9fbbeee3b89c0038000), (unpackWindows 8 3 5 0xcb32f66405a168f665947b00028000), c537t⟩
theorem c537tll_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tll.values = true := by
  decide +kernel
theorem c537tlr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tlr.values = true := by
  decide +kernel
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758285512420) c537tll c537tlr (by decide +kernel) c537tll_closed c537tlr_closed
theorem c537trl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537trl.values = true := by
  decide +kernel
theorem c537trr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537trr.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116512626294) c537trl c537trr (by decide +kernel) c537trl_closed c537trr_closed
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116480392626) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 84733177
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f3ff0f0f033c03c3cf000c3c30fcc03f0
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0c23338fce3cf4cfd03c43f130f4ffd
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 148733177
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030308cce3f38cfd0fc4c3d3cf4ffd
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 212733177
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030f08cce3f38ffd30f4f3d33f40c2
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 404733177
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030308cce3f38cfd03c4c3d3cf4ffd
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 468733177
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc4031fcf3cfcfff0c31
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7c3df3c7ff130f4f3d
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff38ccefff40c2033bcce
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 532733177
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccce3f380033ff400230f4f3d33f40c2
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 596733177
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033338fce000cffd30f4f3d33f40c2
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 724733177
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f033cffc3c3cfcf0cf0f3c033000c3c30fcc0ff0
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383330308cce0f38cfd0ff4c3dfff00f13cf4ffd
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 788733177
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff103c4cf1f3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38333f3380ce3338fcefff7cfd3ff7f3df0f4f3d33f40c2
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 1044733177
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3c03c3cf000c3c30fcc3ff0
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0c23338fce3cf4cfd03c43f130f4ffd
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1108733177
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330308cce3f38cfd03c4c3d3cf4ffd
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1172733177
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330308cce3f38cfd03c4c3d3cf4ffd
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 1236733177
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfce0ccc0f33ff40c230f4f3d33f4cce
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 86333177
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff033cfcf00fcf3c3ff000c3c30fcc3c3c
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f23338fce33f4ffd03c4c3d3cf40f2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 150333177
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf033c3cf0cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0f0ccce03c80ce0f38cfd0ff4f3d03c4c3d03f4ffd
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 214333177
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c0cf3f3cfcc3cf000c3c300cc3ff0
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccce0f38fce3ff40f230f4f3d33f40ce
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 406333177
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3cfcc3cf000c3c300cc3ff0
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8cce3f38cfd03c4c3d3cf4ffd
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 470333177
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf10cc40f1f3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3bfce33380f2033bcce3ff4cfdf3f4f3d30f7c3dfcf7ffd
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 534333177
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccce3f380c33ff433230f4f3d33f40f2
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 598333177
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfce000c3033ff40f230f4f3d33f4cce
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 726333177
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c0cf3f3cfcc3cf000c3c300cc3ff0
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0fcc0f233383ce3cf4cfdfff00f130f4ffd
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 790333177
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cce3f38cfd03c4c3d3cf4ffd
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 854333177
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cce3f38cfd03c4c3d3cf4ffd
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1046333177
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3cf3c03f000c3c30fcc3ff0
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f23338fce3cf4cfd03c43f130f4ffd
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1110333177
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cce3f38cfd0fc4c3d3cf4ffd
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1174333177
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f38ffd30f4f3d33f40f2
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1238333177
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cce3f38cfd03c4c3d3cf4ffd
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 90333177
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffcffc3c3cfcf00f0f3c033000c3c30fcc03f0
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c30e3338fce33f4ffd0fc4c3d3cf4002
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 602333177
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033338fce000c0023cf4cfd3ff430e
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 1242333177
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c38cce33f4ffd0008fce
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 91133177
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcfcc3cf000c3c300cc3ff0
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38cce3f38ffd30f4f3d33f4002
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 155133177
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f31f0c43313cc40f1
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3ff7ffd0008cfdf0f4f3dfcf7cfd
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f338fceff3bf0ef03830e3c38cce
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 219133177
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38cce3f380023cf4cfd3ff4302
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 411133177
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38cce3f38ffd30f4f3d33f4002
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 475133177
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cf1ffc7f3130c7c313cc40f1
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efff4002003bcfd3cf7f3d33f4ffd
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff38cce0c38f0efc3bcce
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 539133177
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38cce3f38ffd30f4f3d33f4002
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 603133177
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38cce3f38ffd30f4f3d33f4002
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 731133177
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcfff0f3c30f3c3cfcf3f30f3c3c3000c0c303cc3ff0
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380330c380ce3338ffd00080fd30f4f3d33f4302
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 795133177
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7ff130f40f1f0c4f31fcc7cf1
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380020038ffdfcf4cfdf3f7ffd
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfceff38cce0c38f0efc3bcce
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1051133177
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3338fce33f4ffd0fc4c3d3cf4002
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 1115133177
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c38cce3f38ffd30f4f3d33f4002
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 1179133177
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccce3f3803300080c23cf4cfd3ff430e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 1243133177
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfce00cc0f3000830e3cf4cfd3ff4cce
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 91933177
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0c3c3cf0cfc333000c3030f0c3f30
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3c4ff1ffc40f1fcf3cfcfff0cf1
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efff4032003bcfd3cf7f3d33f4ffd
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033f3bfce300ccce0c38f0efc3bcce
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 92733177
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcfff00fc0cf3f3cf3f3ff000f3f3000c3c30f3c3c3c
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30c38cce3f3803203c8cfd30f4f3d3ff43f2
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 156733177
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c30f3c3c3cf0cfc
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c583tll c583tlr
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c3ce3f380ce0cc830e3338ffd33f43fd3cf403d30f433d03f4032
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 220733177
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c38cce3f380323cf4cfd3ff400e
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 412733177
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcfcc3cf000c3c300cc3ff0
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c38cce3f38ffd30f4f3d33f4032
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 476733177
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f4cf10cc40f13fc7cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfceff38cce3c3bf0ef33bc0e0038c0efff4cfdf3f4ffd00c830e
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 540733177
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c38cce3f380323cf4cfd3ff4332
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 604733177
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfce000c30300c830e3cf4cfd3ff4cce
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 732733177
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce03cc30e0338cce3ff403230f4f3d33f4332
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 796733177
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38cce3f38ffd30f4f3d33f4032
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 860733177
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0e3338fce0038c0e33f4ffd00c830e
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1052733177
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcf3c03f000c3c30fcc3ff0
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30e3338fce33f4ffd0fc4c3d3cf4032
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1116733177
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38cce3f38ffd30f4f3d33f4032
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1180733177
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c83f23cf4cfd3ff430e
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1244733177
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03cc0323cf4cfd3ff430e
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1308893177
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3d33f4ccef0f00f100c3c3003c03f1
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 2588893177
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccfd33380f100c3c30f0f0c3d
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 3869053177
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfd0308ccef0f00f100c3c3000f0c3d
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 3869853177
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcfcc3cf000c3c300cc3ff0
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0f08cce3f38ffd30f4f3d33f40c2
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 3870013177
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf10cc4f3100c3c30f0f3f31
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff33830f3c3f0c233f7cfd0308cce
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 3870173177
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3c23338fce00083023cf4cfd3ff40c2
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part161
