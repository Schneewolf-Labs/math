import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1739M : Machine 4 := unpackMachine4 3586301527
noncomputable def c1739tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x256605c975335d6495981735d4cd7592566014000025d1c00000500000974b0b95981d4cd7535c00000000025d4c50b959800009753140000000000000800000000025d4c20000000051b7530800000001e51b75314
noncomputable def c1739tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x52c00093a54100014b7946ce9504000001e51e5050100000089e51e5054000015389e51e2d000000000002140400000097530850114b9590097538a0052e565335d4e2802e56600000001404000001b75308501
noncomputable def c1739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1522453110116) c1739tll c1739tlr
noncomputable def c1739trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x14b9400002593a0052e589e51b64e8000014000000b0a0000050097532c2800001546dd4cb0a0052d089e51b39d400052dd4e2794950052e525d4e27994014b94d75389e650052d000000939d6566014000000702
noncomputable def c1739trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1981764025d4cd8b6605d94cd753362c00052de51b7504f14b9594e279481bc000565389e51b7b00014b000000240c52e56400000202795981725d4e265ea56605cd7538997a660147000000240c00052c00097504f
noncomputable def c1739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1522453158226) c1739trl c1739trr
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 834740557579786065) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x35d4e225d4e275389e89e51e7946dd75335d00025d89e51b4e279451b7534cd75300975335d4cd25d4cd000009000000), (unpackWindows 8 4 6 0x52e52e566014b95995981700014b959805000005000000), c1739t⟩
theorem c1739tll_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739tll.values = true := by
  decide +kernel
theorem c1739tlr_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739tlr.values = true := by
  decide +kernel
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1522453110116) c1739tll c1739tlr (by decide +kernel) c1739tll_closed c1739tlr_closed
theorem c1739trl_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739trl.values = true := by
  decide +kernel
theorem c1739trr_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739trr.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1522453158226) c1739trl c1739trr (by decide +kernel) c1739trl_closed c1739trr_closed
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 3) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 834740557579786065) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 3586309527
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cdf0037c0cd000c43ffc3fff00f313cff003fc0cff030fc000000fc03c3f00ffc
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcffffcff0f3fcfccf0cf3c0cc33f20ffc8f3320c0c8f0323fccbf033
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 3586317527
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cdf3337c30df0037cc0df3c3403fc000c430fc000000fc00f3f00f31
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf3ccccff333f33c3ff23c0cc3c32f3f3430320cfc8fc33
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 3586333527
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0fc0ff00c3cf3003c00000c0033033c0
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fff0031c0c73fc33f3cfc0ff0ffc
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdccf4f3dfcf703d3cc7f3100f433d
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff0cfc0ff33cff230c8cf2f3cbff2
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 3586357527
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3f03fc000003c0cf000fc
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f31fcc703dc0c43313ff3ffc00c7331
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1743tll c1743tlr
noncomputable def c1743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcf23fcbff2cff4c323cf7f3dc3f4cf2
noncomputable def c1743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffccc0f33cfcf33fcfc0f
noncomputable def c1743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1743trl c1743trr
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743trl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743trl.values = true := by
  decide +kernel
theorem c1743trr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743trr.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1743trl c1743trr (by decide +kernel) c1743trl_closed c1743trr_closed
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 3586373527
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f7c33d000c40cfc00ff00f313ff00f3c003f00fcc000000f0c000f0030fc
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c3ff23c0ccfccf0c0cbc3fdf3ff7c0fdf3cf43f3df33f433f2
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 3586397527
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df03f43ffc000c40f3100ff033fc000000fc00c3f00ffc
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cf3f33ffccf0cf0ffc8f033f3ff430320cfc8f0f3
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 4875845527
noncomputable def c1746tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb70133a60000a00266b16e60133a602adc04ce981ccc000999c000000004000002671100000004ce2516ec000999c
noncomputable def c1746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ed699d36e4055a674db975d699d36e6eb72674bb100000008a040004e222812adc99d2ec76b72674bb1
noncomputable def c1746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3759976692320) c1746tll c1746tlr
noncomputable def c1746trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5bae04cd74b6b70000c262adc00259396e60000c265bb00000e08002800058a000a99c562aeb70000c26
noncomputable def c1746trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ed60025d3c055813374775d60025d3dd838000483baf604cd74b6bd81335d2660e000120c0558000483
noncomputable def c1746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738064545234) c1746trl c1746trr
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1978906182530) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 15 3 5 0x1b5eeebd957b5bb0e6616ebed6ebadc55b96e62f6b75d602ac0028000), c1746t⟩
theorem c1746tll_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tll.values = true := by
  decide +kernel
theorem c1746tlr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tlr.values = true := by
  decide +kernel
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3759976692320) c1746tll c1746tlr (by decide +kernel) c1746tll_closed c1746tlr_closed
theorem c1746trl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746trl.values = true := by
  decide +kernel
theorem c1746trr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746trr.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738064545234) c1746trl c1746trr (by decide +kernel) c1746trl_closed c1746trr_closed
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1978906182530) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 4891845527
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3320c0c8f032000c43ffc3fff00f313cff003fc0cff030fc000000fc03c3f00ffc
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcffffcff0f3fcfccf0cf3c0cfc3cef3f3bc00e0cfc83ff2f033bf033
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 4895045527
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00ef303833f20c0c83c320ffc803fc000c430fc000000fc00f3f00f31
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf3ccccff333f33fcfce3c0cfcccef3c3bc0cef0f38fc33
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 4927045527
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320cfc83ffc000c40f3100ff033fc000000fc00c3f00ffc
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cf3f33ffccf0cff3ff8f033f00fbc0fef0ff8f0f3
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 8706245527
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130c83fc3ff00313cf00fc00003c030f0cfc
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333c8ff2f0cfff3
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 11269445527
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf31f0c433100c4ffcfff0c31f3f33c033f30c000030000f003fc
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff0ccf0efc3bc0f3038ff2ffc8cf230cbc32f3cbc0e
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 11275845527
noncomputable def c1752tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac2003be500b0800ef940842003be50000280077a4000000004000001ded100000003bda5005800ef940
noncomputable def c1752tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa77cab0400000022810000f688a0610800077e4856003be502b5800ef9402c20001df92b0800077e4
noncomputable def c1752tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779537545536) c1752tlll c1752tllr
noncomputable def c1752tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c2a77cab06b581df2ac1016a77cab04b581df2ac12c2077cab061081df2ac1ac2077cab061581df2ac1
noncomputable def c1752tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c2a03aa0980029ded48a016a03aa09ab5a9df2ac1ac2a77cab04b5a9df2ac1856a77cab04002800048a
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270592707265) c1752tlrl c1752tlrr
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23653722817) c1752tll c1752tlr
noncomputable def c1752trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8560001f2a8b080007caa2d60001f2aab5a80ea826ac2a03aa098b5a80ea826856a03aa0980029dea826
noncomputable def c1752trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6a03bd328b5a80ef4ca856a03bd32a10a80ef4ca016003bf2a805a80ef4ca2c2a03bd32ab0a80ef4ca
noncomputable def c1752trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2978559851690) c1752trll c1752trlr
noncomputable def c1752trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad60005a198b5800168668560005a19a1080016866ac20000336805800ea8662c20005a19ab080016866
noncomputable def c1752trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c32001d4fe154800753fad52001d4fc05480ef53784320000e0e10c8000b1fac320002c7cb54800753f
noncomputable def c1752trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796931) c1752trrl c1752trrr
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890219226) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270562265126) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77b40038000), (unpackWindows 16 3 5 0xad6b0ad4b5ad615842a585405ad6b085605ac2b0842102c2002c00028000), c1752t⟩
theorem c1752tlll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlll.values = true := by
  decide +kernel
theorem c1752tllr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tllr.values = true := by
  decide +kernel
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779537545536) c1752tlll c1752tllr (by decide +kernel) c1752tlll_closed c1752tllr_closed
theorem c1752tlrl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlrl.values = true := by
  decide +kernel
theorem c1752tlrr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlrr.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270592707265) c1752tlrl c1752tlrr (by decide +kernel) c1752tlrl_closed c1752tlrr_closed
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23653722817) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trll.values = true := by
  decide +kernel
theorem c1752trlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trlr.values = true := by
  decide +kernel
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2978559851690) c1752trll c1752trlr (by decide +kernel) c1752trll_closed c1752trlr_closed
theorem c1752trrl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trrl.values = true := by
  decide +kernel
theorem c1752trrr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trrr.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796931) c1752trrl c1752trrr (by decide +kernel) c1752trrl_closed c1752trrr_closed
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890219226) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270562265126) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 11285445527
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ffc00c433100f0cfc00000c00f003fc
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff333fc8c0e3c3bcf3
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 11291845527
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320cc40323cc83fc3ff00fc00003c033f0031
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc333038f0ef0cfcf3
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 11295045527
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320cc40323cc83fc3ff00fc00003c033f0031
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf003fc0ffc3ff33f3cfc333c38c333ccfff3
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 11307845527
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ff3ef0cfc0f30fbc3ef3c8ff2ffc8f3e
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 11311045527
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433130c83fc00003c033f0ffc
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fcf330f8f3ef0cfff3
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 11317445527
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c3233f03fc00003c003f0ffc
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf330f8f3ef0cfff3
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 11323845527
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3fc803e33c8f3203c83f20cc4ffc00c4cfc00003c00ff0c32
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303fcf3ffcfc333cf80fefccfc0f
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 11327045527
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff230c83323cc8ffc00c4cfc00003c00ff0331
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03ff0f033fcf33fcff333cfbc3333cfff3
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 12546245527
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20cc4c323cc83fc3ff03c000000c033f0031
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 15106245527
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc03ff003fc0cff0f3fc0c3f0f0fc000000fc0fc0f3f0fc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ff23c0ccf0ff03cc430323fff3fffc000c433f2
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 16386253527
noncomputable def c1763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff003c0cf00fc0c300cc000030000303cc0
noncomputable def c1763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313ff3ffc00c43fcc3f0cfcf3f33fc
noncomputable def c1763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1763tll c1763tlr
noncomputable def c1763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3c37f0df337c0d0cc4f31fcc430d
noncomputable def c1763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcff2f0c8cf2f3cbff2
noncomputable def c1763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1763trl c1763trr
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1763t⟩
theorem c1763tll_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tll.values = true := by
  decide +kernel
theorem c1763tlr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tlr.values = true := by
  decide +kernel
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1763tll c1763tlr (by decide +kernel) c1763tll_closed c1763tlr_closed
theorem c1763trl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763trl.values = true := by
  decide +kernel
theorem c1763trr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763trr.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1763trl c1763trr (by decide +kernel) c1763trl_closed c1763trr_closed
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 16386261527
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e222815bd800030956f626f19607b300000a0400000022817b3004de2519828009b9c0000000040000026f1100000004de2500028009bac
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5581377c77d5604ddf1d6faa6f15cac14e000120c0558000483660a0000e08002800058aaadf78caac4ab7800965daade0025974002a6f158a
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736551447217) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26e9bc40048000), (unpackWindows 10 3 5 0x1ecc2df5aade55bd6f63eab0156cc140028000), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736551447217) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 16386277527
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff33c03f03cc00000cc00f03fc0
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c34f31fcc4c0df0c433100c703130c7331
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f0c8cf2f3c8fcdff34ccd3c37f0df334c32
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff0fcf3f3f0cc0f3c3cf03f
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 16386293527
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0dff037f30d03cc403fc000c7f00d0c3f0f33c3fcf0f03c000000fc03f0f03cfc
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3f3fcf3ff3fcccfc333ccccf0ff0ffc83c320cfcbffcdff337f3cd0c0c8f033
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 16386301527
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x34003103cc43cfc000000fc00c3f003fc
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc34f30dfcc34fc0d3c037f00d0f037fc0d
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1767tll c1767tlr
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcfcff3cffcff333f0ccf3333c3fc3ff20f0c833f2fff37f0cdff337f3cd0c0c8f033
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 16386333527
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c43313ff3ffc00c4cfcf3f03c00003c00f0f03fc
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f0cfc3f30cbc32f0f7cfdfff4cf2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 16386341527
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c8cf2f3f7ffd30c8ff2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 16386357527
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c8cf2f3f7ffd30c8ff2
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 16386373527
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c8cf2f3f7ffd30c8ff2
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 16386397527
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331f0f7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33c8ff2fff4c32f0cbc33
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 17685445527
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00003c030f0f3c
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32f0c80310ff0ffcfff0331
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1773tll c1773tlr
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0fffcefc3bcceffc8cf2f3c8ff2f03bc33
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 17691845527
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f3200c8c32f0cbf32
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcceff38f0e0038c0ef03bf0e
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff33ccff33f3cfc3f
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 17695045527
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf200c433130c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfffcef0cfc0e3fcbff2f338c3f
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 17701445527
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa978017ab4015355d72f0a97aeabab4000abae6690002deb99a42a5f7aaead000057338944bda0002e700006671100000000004000001e71100000003ce25000280079a4
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5480f37c701535ccdf1ca97deb96ce2a5e001db38a97aeb96ce01520000e0c002800048a000a79c522800000022814bdb55d57912f682f55e400013888a04002e67148a
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685899964) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5eb95d72005c17ad575ae6603cf3389e71bd56baac0038000), (unpackWindows 4 3 5 0x2a5e02a40028000), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685899964) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 17707845527
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 17711045527
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 17717445527
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 17723845527
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf20fc8c3200c4331f0c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfef0f8cfe0ffbc33
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 17727045527
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc333fcbc3ef3fbc3f
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 18946245527
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcff230c8cf2f0cc0313ff3ffcf3f00000f00cfc0ff0331
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 21506245527
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccf23fcbc3f0cc4ffc00c4cfc00003c00ff0c32
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 22786261527
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a6efc2dc72a9bbf0b40005e22281e3340000a040000002281c71800034959a28009b9c000a0026eb000001378940000000040000026f1100e33404de2531c626f1968
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5581377c7e55604ddf1f4538000483000a9bc562b1caa6f15ca0156000120eb8e000965d668a0000e0b95c0137e3dae3978caac405c0137e3d2e380025974002800058a
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 794130852529) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26e9bc40048000), (unpackWindows 10 3 5 0x2b8e171ce335cae005c6395c718cd140028000), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 794130852529) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 22786341527
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331f0f7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f0cfc3f30cbc32f3f4ffdfff4cf2
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 24075845527
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x334e0133b68000a00266b29c60133b682d3804ceda38cd000999c000000004000002671100000004ce2529cd000999c
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800058ae66899db3c78cd0000382a7340000e0805a2676cf100013888a04b4e2676cb1cd3899db2c699a2676cf1
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a0133e3e000a99be8ba99a0009e3ee66800278fb34c812fa2ea718000349b34e0000d262d3204be8ba9cc812fa2e
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x399580097cf0156000120c05581337c7a6560025f3d9a380004832d3204cd76b34c81335daa73204cd76b9a38000483
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776852248142) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711398794) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 13 3 5 0x669c2d394e6b8cd5399cd325a6799a533401694e300028000), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776852248142) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711398794) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 24079045527
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc4c3233c83fc00003c033f0031
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3f3bc33c0ff0ff
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 24085445527
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ffc00c43310cf0cfc00000c00f003fc
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3ff0cff333fc8cce3f3bcf3
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 24091845527
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320cc40323cc83fc3ff00fc00003c033f0031
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfcf33fcccc333338fcef0cfcf3
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 24095045527
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc80ce03c8c323cc8cf200c43fc3ff03c000000c033f0331
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcf3ffcc3333f3bc33fcccc3f
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 24101445527
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe30c8cf23fc8ffe
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 24107845527
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe3fcbc3e33fbffe
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 24111045527
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff8ff233fbc3330c80310cc4cfc00003c00ff0cf2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 24117445527
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff8ff233fbc3330c80310cc4cfc00003c00ff0cf2
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 24123845527
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83fc00003c033f0031
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3333f83fe3ffbc3f
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 24127045527
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c3233c83f20ff003100003c033f0331
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ff8ffef0cccff
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 25346245527
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833130c83fc00003c033f0031
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 1029453547
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf100c4c31f0c70fc33f303c000300003f3cfc
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc32f038cce3f37fcd3fc7ff10f34c32
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 1032653547
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0cf3cdc0343cd30cb0310fc4cfc00000fc00c73f1
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 1035853547
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70310fc73f133f3cfc00000fcc3f0031
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccef338c3300c8c32cf34fcdff3700e
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 1061453547
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf130c7cfc00c7c31c3f3c3c03f3c000003000c0f0cfc
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0f8c32f0c8cfe3f37ccd0f37c0dffc4c0d3337fcd
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 1064653547
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403130c7c31c3f0cfc000300003f3cfc
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfe3f37fcdffc7c0d0f34c32
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 1067853547
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff100c43f13fc4cfc00000fcc3f3cfc
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc323f37fcd30cbc3e
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 1026261547
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3cd30c800d0000cfc00c40cd
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 1029469547
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c3133f3cfc000300000f0031
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e033b0ceff34c320f373cd3f37c32
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 1032669547
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cfc00c70fc00000fc33f3031
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c338ccef33803230c8fcd0f373cdff340ce
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 1035869547
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cfc00c70fc00000fc33f3031
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c338ccef33800ec0380323f37fcd30c80ce
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 1045469547
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc0ce0f3bf3330c80310f34cfc00003003ff0f32
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 1061469547
noncomputable def c1809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f3c3c0000c0030f00fc
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc034ff1c0c43f1cfc7ff1
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1809tll c1809tlr
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe30cf0fec0f80fe33f8c32ff34032cf34ccdf3343cd3f3403e
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tll.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlr.values = true := by
  decide +kernel
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 1064669547
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cfc00c70fc00000fc33f3031
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c3f8cfef3fb03230c8fcd0f373cdff340fe
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 1067869547
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0fef0cbfcd30c8c3ecf370310f37cfc0000cfc00c4fcd
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 3586277547
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc400d0cc73313cc7cfc00c70c000000c033f3031
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c033f0cfc0f30c8cf2cf34fcdff37cf2
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 6146277547
noncomputable def c1813tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f33c03f03fc03303cc000000c0c3003c0
noncomputable def c1813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3730d3c37f0d3cc7f31c0c4331ccc430d
noncomputable def c1813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1813tll c1813tlr
noncomputable def c1813trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc033c0cfc33f3c8ff2ff34c3233cbff2
noncomputable def c1813trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cfcfcc00fc03f0cf
noncomputable def c1813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1813trl c1813trr
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tll_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tll.values = true := by
  decide +kernel
theorem c1813tlr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tlr.values = true := by
  decide +kernel
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1813tll c1813tlr (by decide +kernel) c1813tll_closed c1813tlr_closed
theorem c1813trl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813trl.values = true := by
  decide +kernel
theorem c1813trr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813trr.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1813trl c1813trr (by decide +kernel) c1813trl_closed c1813trr_closed
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 8706277547
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff330c80310f34cfc00003003ff0f32
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 9986277547
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34c32303430d3c34cfc00c43c00000cc03f00331
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcff03c0cff33f0f30fcfc333fcb03303cf3f3
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 12546277547
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0cccf230c8f323fc80310cc4cfc00000c03ff03cd
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcffc3c0cff33cc0ff03fff3fccfcf3003cf0f
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 15106277547
noncomputable def c1817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcf0f0cfcff033c03f00c3cf3030c03303c000000c0003003c0
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0df03700d303430dfcc73313cc7031fff00310cc400d
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1817tll c1817tlr
noncomputable def c1817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8033f3c8c3233c8ff23f343cdcf34ccd03370cdf337fcd
noncomputable def c1817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3ffc0ff3f300ff0f3f0cc0f30fcfc3f
noncomputable def c1817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1817trl c1817trr
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1817t⟩
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tll.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tlr.values = true := by
  decide +kernel
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817trl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trl.values = true := by
  decide +kernel
theorem c1817trr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trr.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1817trl c1817trr (by decide +kernel) c1817trl_closed c1817trr_closed
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 16386277547
noncomputable def c1818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c3133f3cfc00c73c03f03cc00000cc00f03fc0
noncomputable def c1818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d333430dcc34f0dfcc4c0d0cc73313cc7c0d
noncomputable def c1818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1818tll c1818tlr
noncomputable def c1818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc33f3c8ff2ffc8c32f0c8fcd0f373cdff34cf2
noncomputable def c1818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffff0fff3fc3ffc0ffc3fc3cc3f3cfcc0ff
noncomputable def c1818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1818trl c1818trr
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tll_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tll.values = true := by
  decide +kernel
theorem c1818tlr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tlr.values = true := by
  decide +kernel
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1818tll c1818tlr (by decide +kernel) c1818tll_closed c1818tlr_closed
theorem c1818trl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818trl.values = true := by
  decide +kernel
theorem c1818trr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818trr.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1818trl c1818trr (by decide +kernel) c1818trl_closed c1818trr_closed
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 18946277547
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3cd0000cfc00c4c32
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 21506277547
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f3fcbc3303fcc320cc43cd3ff00000f00cfc00c4cf2
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 25346277547
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f34c3233c803100003c033f0331
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcfc3f03ffcff
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 1026293547
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33ccbc33fccc0310f34cfc00003003ff0c32
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
