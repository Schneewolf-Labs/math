import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2889M : Machine 4 := unpackMachine4 2689907297
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff7003dc000400c1303f4f0ccfc33030f0000c33030cc03033cc
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003cc0cffcfc80ff23000c33f2ccfc8c0f2f00c80332f03c8f3f2
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 2753907297
noncomputable def c2890tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf33f3cc0cf30f0ccfc33333cc0c33330f0cc0333030000c030300c3c330cc
noncomputable def c2890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30032300c8c3fd00ff703fdf0ff700fd303f7003d0030700c1003f7c0fd
noncomputable def c2890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c2890tll c2890tlr
noncomputable def c2890trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f23cfcbc3f2c0fc8c3f20cfc8c0f2f03c8c33200ccb0332f0cc803f2
noncomputable def c2890trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033cc00ffffc8c003f003c3ff2cffc8cff203fcb0ff2f3fc8fff2
noncomputable def c2890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2890trl c2890trr
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2890t⟩
theorem c2890tll_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tll.values = true := by
  decide +kernel
theorem c2890tlr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tlr.values = true := by
  decide +kernel
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c2890tll c2890tlr (by decide +kernel) c2890tll_closed c2890tlr_closed
theorem c2890trl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890trl.values = true := by
  decide +kernel
theorem c2890trr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890trr.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2890trl c2890trr (by decide +kernel) c2890trl_closed c2890trr_closed
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 2817907297
noncomputable def c2891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33300c000c030f0cc3c033cc
noncomputable def c2891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccbc3fd00ccb03fdc0307003d00ff4c3fd
noncomputable def c2891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2891tll c2891tlr
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cc0033033c00033ffcbfff2c000c3ff233fcbcff203fcbc332303cbc0f2c3fcb3ff2
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2891t⟩
theorem c2891tll_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891tll.values = true := by
  decide +kernel
theorem c2891tlr_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891tlr.values = true := by
  decide +kernel
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2891tll c2891tlr (by decide +kernel) c2891tll_closed c2891tlr_closed
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 2945907297
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fd003f4c0fd0030433ccc0007003d3c333300c0c3333030000c030300c3c3f0cc
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf3003fc00f03fc8f3f2fcfc8c0030cfcbc0f200fc80332300cbc032303cb33f2
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 2) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 2) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 2) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 3137907297
noncomputable def c2893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0c330f0ccfc33030f0000c03030cc0c3300c
noncomputable def c2893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcbc0fd00ff400fdc000400c1c00f4c0fd
noncomputable def c2893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c2893tll c2893tlr
noncomputable def c2893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc833f2ccfcbc0f2f00c80332303c803f2
noncomputable def c2893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cc00ff003f300303fc8c0030c00c000f
noncomputable def c2893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2893trl c2893trr
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2893t⟩
theorem c2893tll_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tll.values = true := by
  decide +kernel
theorem c2893tlr_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tlr.values = true := by
  decide +kernel
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c2893tll c2893tlr (by decide +kernel) c2893tll_closed c2893tlr_closed
theorem c2893trl_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893trl.values = true := by
  decide +kernel
theorem c2893trr_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893trr.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2893trl c2893trr (by decide +kernel) c2893trl_closed c2893trr_closed
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 3265907297
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff7003dc000400c1303f4f0ccfc33030f0000c33030cc03033cc
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003cc0cffcfc80ff2300cc33f2ccfc8c0f2f00c80332f03c8f3f2
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 3457907297
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf3c0cff033300ccc0f203fcb303300ff400c1c00f7300c000c030f00cf300332
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 2) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 3585907297
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd30ff7f3cc00307003dcc03033cc000c030f0cc3c0f3cc
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cfff2fffc8c03303fc83ff200cc8c0f2f03cb3ff2
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 3713907297
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd0cf3000c1c00f4f00c000c030f0cc033f00c
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf03fc8c033f00ccf0f2303c830f2cc3cbf0f2
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 3777907297
noncomputable def c2898tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccc330f0ccfc333300c000c330300c3c030cc
noncomputable def c2898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032f03f403fd300cb00fd00307003d003f4c0fd
noncomputable def c2898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c2898tll c2898tlr
noncomputable def c2898trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f20cfcb33f23cfc8c3f2303cbc0f200fcbc3f2
noncomputable def c2898trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3033c03cf30f3cc00f300cc30f3cc3cfc00f
noncomputable def c2898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2898trl c2898trr
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2898t⟩
theorem c2898tll_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tll.values = true := by
  decide +kernel
theorem c2898tlr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tlr.values = true := by
  decide +kernel
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c2898tll c2898tlr (by decide +kernel) c2898tll_closed c2898tlr_closed
theorem c2898trl_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898trl.values = true := by
  decide +kernel
theorem c2898trr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898trr.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2898trl c2898trr (by decide +kernel) c2898trl_closed c2898trr_closed
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 3845107297
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff40332c0ff700c100ff4c3fdfcf3333cc3cf3330f0000c030f00cf3000c1
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033ffff2cffc8fff2c0038cff2f3fc80ff230ccbc332c3fc83ff2
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 3848307297
noncomputable def c2900tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3cccc3c030cc000c030300c3c330cc
noncomputable def c2900tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32c0ff4c3fdf0ff700fd0030700c1003f403fd
noncomputable def c2900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c2900tll c2900tlr
noncomputable def c2900trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc8c3f2f0fc80ff2f0cc803f200ccb033230ccb03f2
noncomputable def c2900trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cfc0038c00f3033cfff2f3fc83ff2cffcbfff2
noncomputable def c2900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2900trl c2900trr
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2900t⟩
theorem c2900tll_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900tll.values = true := by
  decide +kernel
theorem c2900tlr_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900tlr.values = true := by
  decide +kernel
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c2900tll c2900tlr (by decide +kernel) c2900tll_closed c2900tlr_closed
theorem c2900trl_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900trl.values = true := by
  decide +kernel
theorem c2900trr_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900trr.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2900trl c2900trr (by decide +kernel) c2900trl_closed c2900trr_closed
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 3851507297
noncomputable def c2901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0cccf333cf000c0c3033c0ff0
noncomputable def c2901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd03070c103f43fd
noncomputable def c2901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2901tll c2901tlr
noncomputable def c2901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xecfc8ff2ffcbf320ccb3323cc83f2
noncomputable def c2901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cfcec3383cecf3bfce
noncomputable def c2901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2901trl c2901trr
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901tll_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tll.values = true := by
  decide +kernel
theorem c2901tlr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tlr.values = true := by
  decide +kernel
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2901tll c2901tlr (by decide +kernel) c2901tll_closed c2901tlr_closed
theorem c2901trl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trl.values = true := by
  decide +kernel
theorem c2901trr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trr.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2901trl c2901trr (by decide +kernel) c2901trl_closed c2901trr_closed
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 3861107297
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc38c0cfc0038033203fcb0c0e0c30433cc003040c30000c0c0300c3c003fd
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 3864307297
noncomputable def c2903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82ae043e132f0d800384cdc36000e130003806f84c000e000de40003be74790000000006020a3800018082ae0000600f0d800384c
noncomputable def c2903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780008c29dc14000e674000006f99d00013a3e674f05000399d01da0021f8000000032010000f9d0806f05000399d
noncomputable def c2903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021900876) c2903tll c2903tlr
noncomputable def c2903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x87ce8780000df3382000147cce08f05000040edc140000e0800000643823c14000e776f0500039dddc14000e7740004e84382
noncomputable def c2903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x783e7453f86e0000143c078000353f55e000214fc00381186c201e001cf6a95780073daa86e001cf6a8f0521f3bd2
noncomputable def c2903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3231157586850) c2903trl c2903trr
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940636597) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7ce887ce747810f00de00200018000), (unpackWindows 12 3 5 0xdc37786cf0dc15786e0abc00786e0abc1478280038000), c2903t⟩
theorem c2903tll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tll.values = true := by
  decide +kernel
theorem c2903tlr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlr.values = true := by
  decide +kernel
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021900876) c2903tll c2903tlr (by decide +kernel) c2903tll_closed c2903tlr_closed
theorem c2903trl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trl.values = true := by
  decide +kernel
theorem c2903trr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trr.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3231157586850) c2903trl c2903trr (by decide +kernel) c2903trl_closed c2903trr_closed
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940636597) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 3867507297
noncomputable def c2904tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf30f3cc3c333f0cc0cf3330f00c3333030000c030300c3c330cc
noncomputable def c2904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c8c032c0ff4c3fdf0ff4c0fdf03f400fd0030700c1c03f403fd
noncomputable def c2904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2904tll c2904tlr
noncomputable def c2904trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcbf3f2f0fc833f2ccfc803f2c0fc8c33200ccb0332f0cc8c3f2
noncomputable def c2904trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfc0038c00ff003f3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c2904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2904trl c2904trr
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2904t⟩
theorem c2904tll_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tll.values = true := by
  decide +kernel
theorem c2904tlr_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tlr.values = true := by
  decide +kernel
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2904tll c2904tlr (by decide +kernel) c2904tll_closed c2904tlr_closed
theorem c2904trl_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904trl.values = true := by
  decide +kernel
theorem c2904trr_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904trr.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2904trl c2904trr (by decide +kernel) c2904trl_closed c2904trr_closed
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 3877107297
noncomputable def c2905tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cccc33033ccccf3330f0000c030300c3c030cc
noncomputable def c2905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30032c0ff4c3fdf0ff700fd0030700c1003f403fd
noncomputable def c2905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2905tll c2905tlr
noncomputable def c2905trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff230fcbc3f203fc803f2c0cc8c332f0ccb03f2
noncomputable def c2905trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cfc00f8c00f3033cfff2f3fc83ff2cffcbfff2
noncomputable def c2905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2905trl c2905trr
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2905t⟩
theorem c2905tll_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tll.values = true := by
  decide +kernel
theorem c2905tlr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tlr.values = true := by
  decide +kernel
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2905tll c2905tlr (by decide +kernel) c2905tll_closed c2905tlr_closed
theorem c2905trl_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905trl.values = true := by
  decide +kernel
theorem c2905trr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905trr.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2905trl c2905trr (by decide +kernel) c2905trl_closed c2905trr_closed
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 3880307297
noncomputable def c2906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c0ff000c0c3033c3ff0
noncomputable def c2906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fd03070c130f4cfd
noncomputable def c2906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2906tll c2906tlr
noncomputable def c2906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff23ccbf3200c8332ccc83f2
noncomputable def c2906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffffb00fc33f3fe03fb0fe0ff8ffe
noncomputable def c2906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2906trl c2906trr
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2906t⟩
theorem c2906tll_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tll.values = true := by
  decide +kernel
theorem c2906tlr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tlr.values = true := by
  decide +kernel
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2906tll c2906tlr (by decide +kernel) c2906tll_closed c2906tlr_closed
theorem c2906trl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906trl.values = true := by
  decide +kernel
theorem c2906trr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906trr.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2906trl c2906trr (by decide +kernel) c2906trl_closed c2906trr_closed
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 3883507297
noncomputable def c2907tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ff03333ccc33c3cf000c0c30f0c0ff0
noncomputable def c2907tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3fd3ff7ffd33f7cfdc3040fdc3f43fd
noncomputable def c2907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2907tll c2907tlr
noncomputable def c2907trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fb3f23fcbff23ccbf32f0c8332ccc83f2
noncomputable def c2907trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fffec03f0cf0ffb3fe03f8cfef3f8ffe
noncomputable def c2907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2907trl c2907trr
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2907t⟩
theorem c2907tll_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tll.values = true := by
  decide +kernel
theorem c2907tlr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tlr.values = true := by
  decide +kernel
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2907tll c2907tlr (by decide +kernel) c2907tll_closed c2907tlr_closed
theorem c2907trl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907trl.values = true := by
  decide +kernel
theorem c2907trr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907trr.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2907trl c2907trr (by decide +kernel) c2907trl_closed c2907trr_closed
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 3893107297
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0403c10cf043fcc0ffc033cc0030433f00f3c0c3f0033c00030303c030f0333c0cff0
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cfc3ffb0cfec0ff8c0cfc3cfb003e03cf80f3203ff4033203fcb00fe
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 2) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 2) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 2) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 3896307297
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd03f04cfc1303043fcc00304c3c13ffc0f3f00ffc0f0f0000c030f00cfc033cc
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3033cc3cf03ffb00fec0ffb0ffe03fc80f320fcc8033203ff43ffd0cccb003e
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 5185907297
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff40332c0ff700c100ff4c3fdfcf3333cc3cf3330f0000c030f00cf3000c1
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cfff2fffcb000f0ffc8cff2f3fc80ff230ccbc332c3fcb3ff2
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 5249907297
noncomputable def c2911tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3cccc3c030cc000c030300c3c330cc
noncomputable def c2911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c8c3fdf0ff40032c03f403fd0030700c1003f703fd
noncomputable def c2911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c2911tll c2911tlr
noncomputable def c2911trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcbc3f203fcb0ff200fcb03f2c0cc8c332f0cc8c3f2
noncomputable def c2911trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033f000f3003cc0cffffc800030ffcb3ff23ffcb0003
noncomputable def c2911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2911trl c2911trr
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2911t⟩
theorem c2911tll_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tll.values = true := by
  decide +kernel
theorem c2911tlr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tlr.values = true := by
  decide +kernel
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c2911tll c2911tlr (by decide +kernel) c2911tll_closed c2911tlr_closed
theorem c2911trl_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911trl.values = true := by
  decide +kernel
theorem c2911trr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911trr.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2911trl c2911trr (by decide +kernel) c2911trl_closed c2911trr_closed
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 5313907297
noncomputable def c2912tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3cccc3c030cc000c030300c3c330cc
noncomputable def c2912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33230ff7c3fd000c803fdc030400fdc03f703fd
noncomputable def c2912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2912tll c2912tlr
noncomputable def c2912trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc80ff2c3fc8cff2c0fc8c3f230ccbc33200fcbc3f2
noncomputable def c2912trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cfc003cc00f3033c0003cffc8fff2fffcb0003
noncomputable def c2912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2912trl c2912trr
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2912t⟩
theorem c2912tll_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tll.values = true := by
  decide +kernel
theorem c2912tlr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tlr.values = true := by
  decide +kernel
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2912tll c2912tlr (by decide +kernel) c2912tll_closed c2912tlr_closed
theorem c2912trl_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912trl.values = true := by
  decide +kernel
theorem c2912trr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912trr.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2912trl c2912trr (by decide +kernel) c2912trl_closed c2912trr_closed
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 5633907297
noncomputable def c2913tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ccfcf3033cc3c333f0ccccf3330f00c3333030000c030300c3c330cc
noncomputable def c2913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c8003230ff7c3fdc00cbc0fd00ff700fdc030400fd303f703fd
noncomputable def c2913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2913tll c2913tlr
noncomputable def c2913trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2c3fc8f3f20cfcb33f2fcfcb03f230fcbc332c0cc8c33200fcbc3f2
noncomputable def c2913trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfc003cc00ff003ffff20000f3ff2f3fc83ff23ffcb0003
noncomputable def c2913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2913trl c2913trr
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2913t⟩
theorem c2913tll_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913tll.values = true := by
  decide +kernel
theorem c2913tlr_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913tlr.values = true := by
  decide +kernel
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2913tll c2913tlr (by decide +kernel) c2913tll_closed c2913tlr_closed
theorem c2913trl_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913trl.values = true := by
  decide +kernel
theorem c2913trr_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913trr.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2913trl c2913trr (by decide +kernel) c2913trl_closed c2913trr_closed
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 5825907297
noncomputable def c2914tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3cccc3c030cc000c030300c3c330cc
noncomputable def c2914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033230ff7c3fd00cc803fdc030400fdc03f703fd
noncomputable def c2914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2914tll c2914tlr
noncomputable def c2914trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff203fcb0ff233fc8c3f2f0cc803f2c0fcbc3f2
noncomputable def c2914trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cfc003cc00f3033c0033cffc8fff2fffcb0033
noncomputable def c2914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2914trl c2914trr
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2914t⟩
theorem c2914tll_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tll.values = true := by
  decide +kernel
theorem c2914tlr_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tlr.values = true := by
  decide +kernel
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2914tll c2914tlr (by decide +kernel) c2914tll_closed c2914tlr_closed
theorem c2914trl_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914trl.values = true := by
  decide +kernel
theorem c2914trr_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914trr.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2914trl c2914trr (by decide +kernel) c2914trl_closed c2914trr_closed
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 6209907297
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff40332c0ff700c100ff4c3fdfcf3333cc3cf3330f0000c030f00cf3000c1
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf000ccfff2fffcb000f0ffc8cff2f3fc80ff230ccbc332c3fcb3ff2
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 7681907297
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f20ff4332c03c0c13330fcc33c003030c0f303fc00fd
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 8965107297
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04fcc3004ff000c033033c0ccc
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c00e0ff43320fcb00f
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 8968307297
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3013c04fcc0004c0133c0ff000c0c303cc0ccc
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0cc83f203f43fd00c800e
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 8971507297
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304fcc3004f0133c0ff000c0c303cc0ccc
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f20ff40320cc800e
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 8981107297
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c00e0cc83f2c03c0c13004f01333003033c0ff03f303fd
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 8984307297
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04fcc0004c0133c0ff000c0c303cc0ccc
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0cc83f203f43fd00c800e
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 8987507297
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304fcc3004f0133c0ff000c0c303cc0ccc
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f20ff40320cc800e
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 8997107297
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013330fcc3004cf000c0c303cc0ff0
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f203f43fd0cc803e
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 9000307297
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c03e0cc83f2c03c0c13004f01333003033c0ff03f303fd
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 9003507297
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff7f0323c3f7f0fd00ff433cc0cc0430f0000c3f0303c3c000c1
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe3033c33fe3cffbf3fe030f8f0fe0ccc80ff2fc0fbf0fe
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 9013107297
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13f30c013c04ff000c00f033c0ccc
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c03e0ff43320fcb00f
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 9016307297
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c03e0cc83f2c03c0c13004f01333003033c0ff03f303fd
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 10245107297
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3f30ccc0f300c1ffc3cf03fc3c3000c0c3033c00cc
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33cf320fc8c323ff40320cc83ce
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 10248307297
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c3cec03f0cf0cc8f320ff4ffd30c83f2
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 10251507297
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf03383cec03cf320fc8c323ff40320cc800e
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 10254707297
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fc83ce30c83323ccb00f
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 10261107297
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc0304ff0ffc0cccfcc0cf000c3c300cc3cf0
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3cec03f30f0cc8f320ff4ffd30c83f2
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 10264307297
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3010304ccc3fc3ff03f33f3033c3c3000c0c303cc3cf0
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83cecc3cc320cc8ffd33f43fd00c8f32
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 10267507297
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0f3b00fc33cf323ff4c320cc83f2
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 10277107297
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0ffb00fc33cf323ff4c320cc83f2
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 10280307297
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0ffb00fc33cf323ff4c320cc83f2
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 10283507297
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f40c133f43fd3330ff0ffc0cf000c3c30f3c0fcc
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cffff83fe3ffb00f33f83f2f0f8f32f0c8332fccbcfe
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 10293107297
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f07ff03330fccf3c03f000c3c3033c0ff0
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c3fec03f0cf0cc8f320ff4ffd30c83f2
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 10296307297
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c3fec03f0cf0cc8f320ff4ffd30c83f2
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 10299507297
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0ffb00fc33cf323ff4c320cc83f2
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 11713907297
noncomputable def c2941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc13cf33f3cc0cf30f0ccfc33333cc0c33330f0cc0333030000c030300c3c330cc
noncomputable def c2941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c332c0cc8c332f00cb0032300c8033230ff403fdc0ff4c0fd003f700fdf03f7c3fd
noncomputable def c2941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c2941tll c2941tlr
noncomputable def c2941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff2f3fc83ff2c3fcbf3f203fc8cff2ccfcbc3f20cfcb03f2f03c803f230fc8f3f2
noncomputable def c2941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3003cf303fcc0fc00f0cc0cf003fc00c3003fffc8c003cc00f3303
noncomputable def c2941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2941trl c2941trr
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2941t⟩
theorem c2941tll_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tll.values = true := by
  decide +kernel
theorem c2941tlr_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tlr.values = true := by
  decide +kernel
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c2941tll c2941tlr (by decide +kernel) c2941tll_closed c2941tlr_closed
theorem c2941trl_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941trl.values = true := by
  decide +kernel
theorem c2941trr_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941trr.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2941trl c2941trr (by decide +kernel) c2941trl_closed c2941trr_closed
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 11905907297
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f300c10ff400c00c0cf03fc0ccc
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cf03000cc030c0f00f
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 12545907297
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03043c13fc00cc00c00f033c0ccc
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c30fcc3f0cf3ccc00f0fc803330cf00f
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 12609907297
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33cf330fc8c33c03c3fd03040fd333003033c0ff03f30332
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 14209907297
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdf03f433ccc000400c1cc030f0cc000c330300c3c3f0cc
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03f303fff3f203fc8c0030cfcb33f2300cbc03200cc8f3f2
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 14273907297
noncomputable def c2946tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3333cccc330f0ccfc33330f0cc0333030000c030300c3c030cc
noncomputable def c2946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff7003200ff703fd30ff700fd303f700c1fcf3000c1003f7c0fd
noncomputable def c2946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2946tll c2946tlr
noncomputable def c2946trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc80ff20cfcb33f23cfcb03f230fcbc332c0cc8c33200fcbc3f2
noncomputable def c2946trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcc003300ffc03fcffc8fff233fcbcff20ffcbfff2
noncomputable def c2946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c2946trl c2946trr
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2946t⟩
theorem c2946tll_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tll.values = true := by
  decide +kernel
theorem c2946tlr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tlr.values = true := by
  decide +kernel
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2946tll c2946tlr (by decide +kernel) c2946tll_closed c2946tlr_closed
theorem c2946trl_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946trl.values = true := by
  decide +kernel
theorem c2946trr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946trr.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c2946trl c2946trr (by decide +kernel) c2946trl_closed c2946trr_closed
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 14337907297
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33230ff7c3fd00ff400c1c030703fd3cf3033ccccf3330f0000c030f0cc033f3cc
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ff3000cc0ff0000cfff2fffcb00030ffc8cff2f3fc80ff230ccbc332c3fcb3ff2
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 14465907297
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4c0fdfc33033cc00307300c0c3333030000c030300c3c0f0cc
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fcc0ff03fc8c003300ff33f23cfc803f200ff403320cfcbf3f2
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 14657907297
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f403fd003f433cc00304c0fd3c333300c0c3333030000c030300c3c3f0cc
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03f303fc003f0c00f3003300fff3f203fcb33f200fc833f23cfc8c003
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 14785907297
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f433cc00304c0fdcc030f0cc000c330300c3c3f0cc
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff03fc8c033f00fcf3f200cc833f2ccfcbf3f2
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 14977907297
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f033303ff303303fc8c0333c0cc00c100ff7300c000c030f00cf300332
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 15105907297
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff7f3cc0030403fdcc03033cc000c030f0cc3c0f3cc
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffffc8c033303ff3ff200cc80ff20ffc8fff2
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 15233907297
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff433cc00304f00c000c030f0cc033f00c
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fcc033f00cff0f20c3cb30f23c3c80ff2
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 15297907297
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff40332303f433cc00307c0fd3c33030cccc33030f0000c33030cc033f0cc
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fff0ffcc0ff300ffc03f00ffcc0330c3cff3f2ccfc8f3f203fcb30f3
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 15371507297
noncomputable def c2955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c0ff000c0c3033c3ff0
noncomputable def c2955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd03070c130f70fd
noncomputable def c2955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2955tll c2955tlr
noncomputable def c2955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b3f23fcbff23ccbf3200c8332ccc83f2
noncomputable def c2955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffff3b03fc3ff3ce033b0ce0f38fce
noncomputable def c2955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2955trl c2955trr
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2955t⟩
theorem c2955tll_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tll.values = true := by
  decide +kernel
theorem c2955tlr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tlr.values = true := by
  decide +kernel
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2955tll c2955tlr (by decide +kernel) c2955tll_closed c2955tlr_closed
theorem c2955trl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955trl.values = true := by
  decide +kernel
theorem c2955trr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955trr.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2955trl c2955trr (by decide +kernel) c2955trl_closed c2955trr_closed
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 15381107297
noncomputable def c2956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3303cf00c3303330000c030300f0c030f0
noncomputable def c2956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f73cc1cc0f400c1cc0073c01ccc0730c1
noncomputable def c2956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2956tll c2956tlr
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333fcc33f303fcc03f30338ccce330fccc0e03fc8c00e00cc800fd033f403fd00fc8c30e
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c2956t⟩
theorem c2956tll_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tll.values = true := by
  decide +kernel
theorem c2956tlr_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tlr.values = true := by
  decide +kernel
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2956tll c2956tlr (by decide +kernel) c2956tll_closed c2956tlr_closed
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 15384307297
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x307303d0cc073001cf00733010000430cc0cf303c30000c030300c3c03001
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330fcc0ff303380c0e33038c03f0003803f203fc80032003f403fd00cc8c00e
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 15387507297
noncomputable def c2958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30c01f333ff03330fccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd03f4c3d3cf4cc103070c13f070fd
noncomputable def c2958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2958tll c2958tlr
noncomputable def c2958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0effcb3f23fc800efccb3323ccbc32c0c8c320cc83f2
noncomputable def c2958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fcfceff3b33f0f380cec338f0e0c3b30efc3b3ce
noncomputable def c2958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2958trl c2958trr
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2958t⟩
theorem c2958tll_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tll.values = true := by
  decide +kernel
theorem c2958tlr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tlr.values = true := by
  decide +kernel
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2958tll c2958tlr (by decide +kernel) c2958tll_closed c2958tlr_closed
theorem c2958trl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958trl.values = true := by
  decide +kernel
theorem c2958trr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958trr.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2958trl c2958trr (by decide +kernel) c2958trl_closed c2958trr_closed
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 15400307297
noncomputable def c2959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30ff000c0cf0f3c3ff0
noncomputable def c2959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfd03070c130f7cfd
noncomputable def c2959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2959tll c2959tlr
noncomputable def c2959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3fcbff200f83f2ccc8f32fccb3f2
noncomputable def c2959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffec3f83fecffbffe
noncomputable def c2959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2959trl c2959trr
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2959t⟩
theorem c2959tll_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tll.values = true := by
  decide +kernel
theorem c2959tlr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tlr.values = true := by
  decide +kernel
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2959tll c2959tlr (by decide +kernel) c2959tll_closed c2959tlr_closed
theorem c2959trl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959trl.values = true := by
  decide +kernel
theorem c2959trr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959trr.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2959trl c2959trr (by decide +kernel) c2959trl_closed c2959trr_closed
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
