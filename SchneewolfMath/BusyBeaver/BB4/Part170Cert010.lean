import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c606M : Machine 4 := unpackMachine4 10637413217
noncomputable def c606tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8d30b7adf43148adeb7d02d30b7adf40b48adeb7d0c530005a680002adeb7d08d22b7adf40b4c00169a08d22005a68314880169a0000a001a68000000001800000b7ac6000001a6b1802d22005a68234c00169a0
noncomputable def c606tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x291a3d6f5c50000034d65405a3d6f5c50000f5bd6540003d632810001358ca040004d6f595c53169adf40b4c5a6b7d08d3169adf42348da6b7d0000b69adf40b48da6b7d0c52369adf400000003281
noncomputable def c606tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387703605200) c606tlll c606tllr
noncomputable def c606tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x298a02d38e101680b4e38691a02d38e1a46935be38698a3d6f8e1016935be38698a4d6f8e10168f5be38691a02d35c5a6280b4d71698a4d6f5c5016935bd71691a4d6f5c501680b4d71691a3d6f8e1
noncomputable def c606tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb4c1a6ca228d2269b288b1489a6ca22000a69b288a34c2deca22c530b7b2888b489a6ca22c522b7b2888b48adeca228d22b7b2888002da6b40e000ab7ad0380029a6b40e000ab7b2888b4c2deca22
noncomputable def c606tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c606tlrl c606tlrr
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854607058373) c606tll c606tlr
noncomputable def c606trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a00d3c32a46935bf0ca98a4d6fc32a628f5bf0c805a3d6fc32a468f5bf0c805a4d6fc328d3169b288b148da6ca222d3169b2888b48da6ca22c53069b2888002da6ca228d2369b288b14c5a6ca22
noncomputable def c606trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x234c1a6b43ec52269ad0f8b4c1a6b43e2d2269ad0fa34c2deb43ec530b7ad0fa3489a6b43ec522b7ad0f8b48adeb43e8d22b7ad0fa91a02d3c32a628034f0c805a02d3c32a6280b4f0c8b4c2deb43e
noncomputable def c606trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824478735410) c606trll c606trlr
noncomputable def c606trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x314c001644e2d30005913a34c001644e8d22005913b14c000644e2d22005913b148801644e2d30001913a34c5a6b43ec53169ad0fb148da6b43e2d2369ad0fa348da6b43e2d3169ad0fa34c000644e
noncomputable def c606trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29840000b5ba6100b4d8be9140000b5b01500b4d8be91400d362fa610034d8be91402d362fa61135bd8bc0544d6f62fa45135bd8be9143d6f62fa6100002c6c0543d6f62fa610f5bd8bc05400d362f
noncomputable def c606trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579075) c606trrl c606trrr
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387683157054) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425610488354) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d301a735bdeb7da6b34d6b7ac0030000), (unpackWindows 11 3 5 0x18a6234c1698a62948d005a62918d225a440028000), c606t⟩
theorem c606tlll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlll.values = true := by
  decide +kernel
theorem c606tllr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tllr.values = true := by
  decide +kernel
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387703605200) c606tlll c606tllr (by decide +kernel) c606tlll_closed c606tllr_closed
theorem c606tlrl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlrl.values = true := by
  decide +kernel
theorem c606tlrr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlrr.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c606tlrl c606tlrr (by decide +kernel) c606tlrl_closed c606tlrr_closed
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854607058373) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trll.values = true := by
  decide +kernel
theorem c606trlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trlr.values = true := by
  decide +kernel
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824478735410) c606trll c606trlr (by decide +kernel) c606trll_closed c606trlr_closed
theorem c606trrl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trrl.values = true := by
  decide +kernel
theorem c606trrr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trrr.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579075) c606trrl c606trrr (by decide +kernel) c606trrl_closed c606trrr_closed
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387683157054) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425610488354) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 10637573217
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fd3008f020fc00f100c0c303cc03f1
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c33338fcec00f3c3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 10638053217
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c083f100f40fd03c03f000c0c303cc00f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3c3c03f30fc00f3033c38cce3f3b0c3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 10638213217
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e3008f0200380f10fc4f3000c0c300fc00fd
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3c3c03f30f0c0f3033f38003c00f0c3
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 10638373217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0008c023c080f10fc4f3000c0c300fc00fd
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c00fc03f30fcc0f0c33f38003c00f3c3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 10639653217
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fd30c8f320fc00f100c0c303cc03f1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c33338fcec00f3c3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 10639813217
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23038f3200c8c3203c80f10fc4f3000c0c300fc00fd
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f303c30cfce0338ccec00f3c3
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 10639973217
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc8c0e03f4c320cc83f003c433000c0c303cc03f1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03f30f033c0c3c30f0033338fcecc0f3c3
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 14476933357
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03003f003fc030f0000c030300f0c03cf0
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc73fcc003c73cccccc333f0ccc33333cc
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38300e0f03800fd330f4c33d33cf403fd
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf033000ccc0330c0cc0ff
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 14476933577
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad5401e67a005502f99e8aaa2000137005500799e82d5401e67a15a68000b98000a001a6a00001a6f180000000006015a68000180aaa20001230aa880064cc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5adf33aa92d6b7cceaa4b5a8f33aa9ad6a3cceaa4002df33aa90000034de540028f33aa9ad540be67a000000032810001378ca0405a8f33aa9
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778734377448) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a807954e2d6a01e5538b550009d46ad54002751805500c9d46aab4005f2d4002800050e2ab4000f2d6aad0003cb52ab4005f2d40029a6f50e
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5500178e7ad54005e39c05500d38bf2d54000e39eb5500038e701540000c0eaad00006a7016a0be5538b5a82f954ead6a0be5538aad00066a7
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979231405390) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979330734761) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5f201e400b80d334de00180018000), (unpackWindows 10 3 5 0x2aad155aad6a5ad405ad6aa2d5402a80028000), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778734377448) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979231405390) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979330734761) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 15756933237
noncomputable def c616tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f030fc3c3f00cfc003f0000c03030cc0c303f0
noncomputable def c616tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc0cff0fcfc00ff0c3fc3cff0
noncomputable def c616tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c616tlll c616tllr
noncomputable def c616tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c0ccc003000ccc0333c0cc
noncomputable def c616tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13ff33ffcc003c43fccc3f30cfccf3f333fcc
noncomputable def c616tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c616tlrl c616tlrr
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c616tll c616tlr
noncomputable def c616trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd3ffc7fff1cc0f43ff1c3fc4cff1f3fc73ff1
noncomputable def c616trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffdc3ff4cffdf3ff733fd303f7c0fdcc3f40ffd
noncomputable def c616trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c616trll c616trlr
noncomputable def c616trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fce3cf3bf3ce0ff3833ce3fff7fffd0c03b33ce
noncomputable def c616trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0fffff38c003303fcc3ff
noncomputable def c616trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c616trrl c616trrr
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c616t⟩
theorem c616tlll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlll.values = true := by
  decide +kernel
theorem c616tllr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tllr.values = true := by
  decide +kernel
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c616tlll c616tllr (by decide +kernel) c616tlll_closed c616tllr_closed
theorem c616tlrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrl.values = true := by
  decide +kernel
theorem c616tlrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrr.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c616tlrl c616tlrr (by decide +kernel) c616tlrl_closed c616tlrr_closed
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trll.values = true := by
  decide +kernel
theorem c616trlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trlr.values = true := by
  decide +kernel
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c616trll c616trlr (by decide +kernel) c616trll_closed c616trlr_closed
theorem c616trrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrl.values = true := by
  decide +kernel
theorem c616trrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrr.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c616trrl c616trrr (by decide +kernel) c616trrl_closed c616trrr_closed
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 15756933277
noncomputable def c617tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab0fabeb01aa68016aa8c41a005aaa3106daafaa82a9b6abeaa1aa6daafaa82a9a005aaa3106beafaa82a9afabeaa1aa6beafaa8000a001aaa0000000018000006abc6000003eaf180000afabeaa0002daafaa8
noncomputable def c617tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d555e9c4c015557a71314d555e9c4c562003271314d500c9c4c8354032713218800c9c4cc430005ab00aac0016ac06ab0005ab01aac5aafac0c430fabeb00aac5aafac0c4316abeb0005500c9c4c
noncomputable def c617tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1832943024832) c617tlll c617tllr
noncomputable def c617tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540b55ed558855f57b5862157d5ed54d555f57b5000157d5e5405555f57b5835557d5ed400055e328186200b27130000000328183540b2713218855e9c4c01540b271314d502c9c4c56200b2713000000d5795
noncomputable def c617tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3109daaf4d52aa76abd355aa9daaf4d56aa6fabd3571099aaf4d52aa6fabd357109beaf4d52aa66abd355aa980064d5c426001935618802d57b583540b55ed558802d57b52aa60019355aa99aaf4d5
noncomputable def c617tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431569258421) c617tlrl c617tlrr
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479706319948) c617tll c617tlr
noncomputable def c617trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb6abd4380029aaf50e000afabd43a18802d56e183540b55b8558802d56e1000a000143805502d56e1562157d5b8618855f56e1535557d5b85aa980164d5c426005935405555f56e1835557d5b854d502d56e1
noncomputable def c617trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa69aaf5566ab0005a09b10c0016826c4316abe098aac5aaf8266ab16abe098aac00168266ab0fabe09b10c1aaf8262ab0fabe098aac1aaf8266ab0001a09b10c00068266ab06abe09b10c3eaf826
noncomputable def c617trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365692454) c617trll c617trlr
noncomputable def c617trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x835403566fc05500d59bf535403566fd5880000b1bc41a0059558055000030386200002c6caa680165566a9b6abd55b106daaf556c41afabd55b1069aaf5562a9afabd559aa6beaf5562a9b6abd559aa68016556
noncomputable def c617trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21880000b5b83540002d6d5880000b5b86200b566fe0d502d59bf56200b566fd4d50000b5b01540b566fd58855f59bf862157d66fd4d555f59bf862003566fc05555f59bf835557d66fd4d502d59bf
noncomputable def c617trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479617108415) c617trrl c617trrr
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1831428879702) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732694668501) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1605ab57d406adaaf7d5e6abc0030000), (unpackWindows 13 3 5 0x62186ab055621882b10c41ad534aa6c1aa535402a80028000), c617t⟩
theorem c617tlll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlll.values = true := by
  decide +kernel
theorem c617tllr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllr.values = true := by
  decide +kernel
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1832943024832) c617tlll c617tllr (by decide +kernel) c617tlll_closed c617tllr_closed
theorem c617tlrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrl.values = true := by
  decide +kernel
theorem c617tlrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrr.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431569258421) c617tlrl c617tlrr (by decide +kernel) c617tlrl_closed c617tlrr_closed
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479706319948) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trll.values = true := by
  decide +kernel
theorem c617trlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlr.values = true := by
  decide +kernel
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365692454) c617trll c617trlr (by decide +kernel) c617trll_closed c617trlr_closed
theorem c617trrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrl.values = true := by
  decide +kernel
theorem c617trrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrr.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479617108415) c617trrl c617trrr (by decide +kernel) c617trrl_closed c617trrr_closed
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1831428879702) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732694668501) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 15756933337
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4cccc003c403f0000c030300ccc0c0cc
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc003303fc300ecccf400fd033f433ce
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 15756933397
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0f400f103fc7303d00fc00c0c000c030300f0c0c0cc
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff3300cc3030cc0c00030c0383c0e0cf38c003
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 15756933437
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3303cccfc00ff00ffc3f03000fc33030000c030303c0c033f0
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fc3cff003fc30ff033fccc3f0f0fcfc0f0c0fc0c3f3f0fc
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f4f0fd003f4c0fd0c3f400f103fc4fffc33ff33ffcffff3303d
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fce3000cc0ffcfff4300eccff40ffd33ff433ce
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 15756933457
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000cc0ff003f4300e0cf3800f103fc403f0000c03030303f3303d
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 15756933477
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x330c8016ac00154032733330cdaadac0cc32dab6b00aacdaadac02ab2005ab00002b6adaa8000b6ab6aa000036af180000000006000001aaf180000a001aaa0aacb6adac0
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc26dab5354aa9daad4d5000156d5e54aa980064d52aa6dab535400000032810001578ca0559802c9ccc566156a733219855a9ccc86600b2733000000d5795
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906838220) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab2001a098aacb6ad826000a00014380029aaf50e000adabd43805502d56e556600b55b9559855b56e5cc26005935405555b56e5866156d5b9619802d56e5
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15556d66fe1980000b5b56600b566de19802d59b7015403566fd5980000b1b566156d66df30c80168262ab36ab609b30cdaad82601540000c0e19855b59b7
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3508106090534) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3507338532053) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d5ab6a0355b579aafb55adab40030000), (unpackWindows 7 3 5 0x19864aacc330566002a80028000), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906838220) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3508106090534) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3507338532053) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 15756933537
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7303d30ff0cffc003c40ff00ffc003f0000c030300cfc0c0fc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fce3000cc0ffcfff4300ecc3f733fd03ff433ce
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 15756933597
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f7333d033c4ccfc003c40ff103cf03f3000fc00330000c030300ccc0c0fc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fcccff30f0c0cc33330c33c33000c3f0e0cf38300e003f40cfd0cc38c0c3
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 17036933217
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a86c1f37a06a1a0041e80002c1f37a02a1b07cde8000280067a00000000060000019eb180000137ac600a8680107a0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4350083e6d40003e6f5950150083e6d40003d632812a1b37cde81a86cdf37a00000000ca0400000cf595
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752826272) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a1b07cd0f9a86801043e2a1b07cd0f8002cdeb40e4350f9be6d4002800040e000a67ad038a86800643e
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4350f9bdb3d0d400008434350083db3c05400cf6af6a1b37cd0f805400003034350000206c0543e6f6af
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723381072958) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22614047157) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26f9c1f30020f9bc10780cf9bd667ac0030000), (unpackWindows 6 3 5 0x1a86950d435002a00028000), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752826272) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723381072958) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22614047157) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 20876933217
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00c0fd03c43f10fc003030c0cf03fc03fd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 22156933377
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001788ca04002eaf17642e72006afc0b9cde3abf0000a001ae80002de3aba0000000006000001af11800001abc46000005e2cbc8
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040e000a6bc503805c80cbcf101720d2f3c405cc74bcf1000babd728405c83578e50000035e2540004757895000a6bd728405cc7578e5
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72970881) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339e0000d1b01506bc74cc05cc757e56000b78b117805400003032e7378eb8b805c80d7e56000178ba458b9c8006e2e2e72006b8b805c8357e56
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339e1af1d6bce79abc75acb9e001a5df2e7978e977f39e0000d6b01500d5eb1c0544757ac700246bc58ec0096af163b0150035eb1cb9e00065df
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22660717875) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783225870) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1d001a8eae0d5c06beaf135e378b00030000), (unpackWindows 4 3 5 0x2e7202e40028000), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72970881) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22660717875) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783225870) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 22156933577
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3281017390001abf0067390001abf00000506af17e400000000001800000001af11800000500006ba00001906af17e4
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1906af5cf1000b9000cbcf1003390034bcf1000b9003578e500000000d78950000501af5ca100000d5e2dcc900339003578e5
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 904016513) c628tll c628tlr
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce73c00000d6b0173c000065df0673c0001a5df000a8000d7ac72e73c00000d1b0001206af16bf0033c00357ac700000d5e2f966000b9000d7e560033900357e56067390001ae2e0000501af140e00000d5e2f9160173900006e2e0001906af1e36000a800000303
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837518) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x1a00357000d706af101af10000600000), (unpackWindows 7 4 5 0x67390173900339000b9000190000500000), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 904016513) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 3) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837518) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 23437253217
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43f1c0f40fd0fc0ff000c0c3033c00f1
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff003c0ff0ff3038ccecff4cc23f08fce
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 23437413217
noncomputable def c630tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x439a716621ce59c59888b967166222829c7770420a71ddc1c829c77704396716621c819c7770005a7165010819c77700050063c800000003000003cb0c0000192c30000567165022819c7770
noncomputable def c630tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x18f2c5400000c5010002c31405ce40ca9d08b9014a7410e40ca9d08b9032a7410e40529d07200326ea22800c9ba88a000c6ea22e69c598842000c6ea1c80031ba84200326ea1ce40529d0
noncomputable def c630tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 124128090504) c630tlll c630tllr
noncomputable def c630tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x150ca9c7960714a71e5e62529c79798b1671e5150c59c7960731671e5150529c7960731df981e62c9be6045431df981150c9be604540c6f98181c31be607988c6f98181cc9be60798b1df981
noncomputable def c630tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1ce403346e8a0032a9790e403346e8a0014a97908001aa5e720014a979c800caa5e15018f7938014f4d0220056534088014f2c80ee62ca9c79401400080e00564b2038543165e4e
noncomputable def c630tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139371114981) c630tlrl c630tlrr
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 51792661) c630tll c630tlr
noncomputable def c630trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x720a67724a28199dc92420a67724908199dc9281cc6f81eb98b1be07a720667724b98b25e07ae6251781ea07325e07a15019781e90e40cb46e739032d1ba2e40cb46e81c51781e85431be07a
noncomputable def c630trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x420a7192f9c819c64be8a067192fa2e699e2b2439a678ac9ce699e2b242067192f9ce599e2b2e62ca97a790e599e2b2e625297a7a073165e9ee62c597a7a0714a5e9e81cca97a7a2e599e2b2
noncomputable def c630trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 148220009618) c630trll c630trlr
noncomputable def c630trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x71e671bd9e0a800325341e671bd9f9d000143314818f4cbc52316532f41e0065cfc520000603739a71b37a2e69c6cde8b9671b37a2829c64be439671b379ce59c6cde439a71b37a0a8000c1b
noncomputable def c630trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x39d00032cbe6cca99f1e0a80032cbe6c5299f1f9b31667c78245299f1e0932a67c789e0325e9e2780517a771e0325e9e27a9c6f6741ea71bd9dc7a9c6f6771e0145e9e0931667c7
noncomputable def c630trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 148069183335) c630trrl c630trrr
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122450371774) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 149854303342) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x32a71671ca9529c5901418f00c64b3cb006000), (unpackWindows 11 2 6 0x8b9739439e628a072042081c150005000), c630t⟩
theorem c630tlll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlll.values = true := by
  decide +kernel
theorem c630tllr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tllr.values = true := by
  decide +kernel
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 124128090504) c630tlll c630tllr (by decide +kernel) c630tlll_closed c630tllr_closed
theorem c630tlrl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlrl.values = true := by
  decide +kernel
theorem c630tlrr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlrr.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139371114981) c630tlrl c630tlrr (by decide +kernel) c630tlrl_closed c630tlrr_closed
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 51792661) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trll.values = true := by
  decide +kernel
theorem c630trlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trlr.values = true := by
  decide +kernel
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 148220009618) c630trll c630trlr (by decide +kernel) c630trll_closed c630trlr_closed
theorem c630trrl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trrl.values = true := by
  decide +kernel
theorem c630trrr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trrr.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 148069183335) c630trrl c630trrr (by decide +kernel) c630trrl_closed c630trrr_closed
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122450371774) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 149854303342) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 23437573217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b00333083f103f43f000c0c3003c4fc2
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 23438053217
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083f10cf40fd03c03f000c0c303cc00f1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c38cce3f3b0c3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 23438213217
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830e03f4cc23f083f003c433000c0c303cc03f1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcf0f03fccfc0c3c30f0033338fcecc0c3c3
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 23438373217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4f3000c0c300fc00fd
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcc0f0c33f3b0030c0f3c3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 23439173217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03f4cf23fc80f100c0c300fc03f1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3f3b003c0ff0ff
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 23439653217
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00ccf203f43fd03c403030c03f00fc4ff2
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 23439813217
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203f4cf20fc80f100c0c300fc03f1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff00333383ce3f3b03f
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 23439973217
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e03f4cf20fc83f003c433000c0c303cc03f1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3ff0c30f0f0033338fcecc0f3c3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 24716933257
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccc33f3b0033f0cc0e0fc40fd0c3003030c03f003c4cce
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 24716933457
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3cfcf03f000c0c30f0c033c
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff1ffc7cf1fff00f133c43f1
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef338c0ef3f4ffdfff7c0e
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfc3c00ccc3f30ffc3
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1676941217
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f13cfc7c0f100fc433f1cc0c000f1000c300300c0c0c0f1
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cf0cefc338c0030c03b300e003f4c0fdf03f430ce
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 2957101217
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f403d03f4ff10fc73f1ffc4cf103c70f1f0c0030c0c0c3000c7cf1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33ffcef338fcec00fc0e3008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 2958701217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfd00f4ff1ffc40fd0fc40f1c3c7c3000c0c3000c73f1
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f3338c323038ffd0ff73fdfff7cce
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 4237101217
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f3bc0e000800e30380ce
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 4238381217
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f3bc0e000800e30380ce
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 4238701217
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f3bc0e00c800e30380ce
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 4239981217
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f133c40f1c3c7cf13cc0330ccc0c3000c3030f0c3f30
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc80323ff7ffd0ccbcfd0ff70fdffc40fd33f73fd
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cfcef3383ceff3bf0e033830e303bc0e3c38cce
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3c3003f0c3cc0c0c30f0f00f
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 10638381217
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c0033038ccec00c0fd00080f100c0c300fc4c02
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 10639981217
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320fc40fd30c8f3000c0c300cc00f1
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f00fcc3f3033c38ccec00c0c3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 14476941217
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0cfc4f3f1fcfc400f1000c03030cc0c003f1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fcf0cef03f4300e0c33bf0ce
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 15757101217
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f4c3d03f4ff10fc73f1ffc4cf103c70f1f0c0030c0c0c3030c7cf1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fffcef338fcec00fc0ef008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
