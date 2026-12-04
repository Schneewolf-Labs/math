import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1642M : Machine 4 := unpackMachine4 15176717217
noncomputable def c1642tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1765d854000000328100017624a067a780098d000000000600aa780098d02e9e00263400550000281
noncomputable def c1642tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f40c5e6c753d5d979b101740c5e6c75350000c252a8a0026874ba98009a1d9ea6002687405d5d979b1
noncomputable def c1642tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75068949) c1642tlll c1642tllr
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xacbb349a7a98000382000a000143b53d01319f1d4f51e5d93753d00009e12a8a0000e0b53d031764dd4f5765d93405d031764dd4f404c78f753d47979b1015404c78f405d0131e3d0175765d93405d479764d
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25039567281) c1642tll c1642tlr
noncomputable def c1642trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ea7cbb357a7a9e2ecd5e2ea7cbb357a7a9b2ecd5e000bcbb349a7a980095462ea6cbb3578ba9e2ecd5e
noncomputable def c1642trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15404d1e5c00032ec4830001cbb120d45380004839ea60063578ba9a63cd5e9ea698f357b5338000483
noncomputable def c1642trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801414155614) c1642trll c1642trlr
noncomputable def c1642trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ea698f2fac002a63cbeb2ea698f2facba9f2ecbeb9ea78bb2fac002f2ecbeb9ea7cbb2fac002e2ecbeb2ea6cbb2fae7a9b2ecbebd4f404d1f3e7a98018bab000a98f2eac05d01347cf000acbb2facba9e2ecbeb
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801414155179) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774819110) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x98f000c4797062f765c098f2ecc5d8cbb00048000), (unpackWindows 8 3 5 0xd4f402ea7a99753015455140028000), c1642t⟩
theorem c1642tlll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlll.values = true := by
  decide +kernel
theorem c1642tllr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tllr.values = true := by
  decide +kernel
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75068949) c1642tlll c1642tllr (by decide +kernel) c1642tlll_closed c1642tllr_closed
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  decide +kernel
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25039567281) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trll.values = true := by
  decide +kernel
theorem c1642trlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trlr.values = true := by
  decide +kernel
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801414155614) c1642trll c1642trlr (by decide +kernel) c1642trll_closed c1642trlr_closed
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801414155179) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774819110) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 1096733537
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3cf0f33f000c0c300fc0ff0
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff38c0e3ff7ffd30c8cce
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 1096773237
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc33c3c4cfd30cb3ccc0c40cc00c000c0f300f1
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 1096773257
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0ffc03f000c0cf0f3c33f0
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13f33fccc0c70f1
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1645tll c1645tlr
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f703d03f70fdf3f7ffd
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 1096773277
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f13f33fccc0c70f1
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdc0f40fdc3f43fd
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff3bcce033b0ce33383ce
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 1096773337
noncomputable def c1647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc03cf0cf3c003f0cfcc030f0000c00f300fcc330f0
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc400f1033c4c3f100f30c3cc03fc03ff0cffc0c031
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1647tll c1647tlr
noncomputable def c1647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4ccfd00ff4c3fd0c3f730fd300f4cf3d303f40cfd
noncomputable def c1647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf33ce0ff3b3fcecc33b3ccecc0c8300e0fc3833ce
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1647t⟩
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tll.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlr.values = true := by
  decide +kernel
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trl.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trr.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 1096773377
noncomputable def c1648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ff00f333cc0fc33f000c0cf0f3c0ff0
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f703dc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1648tll c1648tlr
noncomputable def c1648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc38f32fcc8c0e30c8332cff4ffdfff7332
noncomputable def c1648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1648t⟩
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tll.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tlr.values = true := by
  decide +kernel
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648trl.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648trr.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 1096773397
noncomputable def c1649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f0ccfc00ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf40ff133fc4c03d003c40cf100f30c3cc300c4c3f1
noncomputable def c1649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1649tll c1649tlr
noncomputable def c1649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0380ffd33ff73032333f403fd0c3f730fd033f4c3fd
noncomputable def c1649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcccf03303ccc3f33ccf383fcecc33b3cce0cf3b3fce
noncomputable def c1649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1649trl c1649trr
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1649t⟩
theorem c1649tll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tll.values = true := by
  decide +kernel
theorem c1649tlr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlr.values = true := by
  decide +kernel
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1649tll c1649tlr (by decide +kernel) c1649tll_closed c1649tlr_closed
theorem c1649trl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trl.values = true := by
  decide +kernel
theorem c1649trr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trr.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1649trl c1649trr (by decide +kernel) c1649trl_closed c1649trr_closed
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 1096773437
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 1096773457
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfd30c8c0ec0c40f100c03fccff30f1
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 1096773477
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc3fc3ff00fc003033c3cf0cfc33fc
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 1096773537
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc3fc3ff00fc003033c3cf0cfc33fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 1096773557
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc3fc3ff00fc003033c3cf0cfc33fc
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 1096773597
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd30ff0c031003c43ff0cffc333f0000c033f003fc003fc
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30ff38f03303fcf30320c0380ffdcc3f4c3fd33ff433ce
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 1096781217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7ff1cfc4ff1c0f4cf1f3c40f100c3031c3c43f1
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c323038ffd0ff73fdfff7c0e
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 8776797217
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc40cf130fc40ff1cfcc0c031000c00f300fcc000f1
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff403fd30ff40ffdcc3f40cfd33cf4c0fd0c3f4ccfd
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc3fcecff38f033cf33833ce0c0383f0ecc33b33ce
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c3ff3cffcc03cf0cfcf33f30f3cf3cf300fcc0ff3
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 21576797217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff40ffd303f430fdcc3f4c031003c43ff0000c00ff0cffc00ff1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff03fcc3ff3cffccf0330cfcc33cecc0c8300e0ff3b33f3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 1160693217
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3c0cc330eccc3830cecc0c8300e303340ccd33337300e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 15240717217
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a98006b5940004631f55000ba8c7d554590000d2501540000a040000003281000118c7cf407eea318f8001fa8c63e000aea318f8002b18c63e000000001802dfa006a3a0007c6318f801fb18c63e005a83518f8
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16e0d6bb9caa2801accb000ba8fab7c003c63eea7000118f9e5c000463ea9f01540d6b2cd45380004832a8a0026478002eb59baa000a000143805b8351f752a8a0000e0800047c938201540d65858000463e483
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013129077) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118f81ad001a06a3a8c63188000), (unpackWindows 6 3 5 0x5b80aa000e55140028000), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013129077) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 1160733537
noncomputable def c1661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c1661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c1661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1661tll c1661tlr
noncomputable def c1661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c1661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1661trl c1661trr
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1661t⟩
theorem c1661tll_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tll.values = true := by
  decide +kernel
theorem c1661tlr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tlr.values = true := by
  decide +kernel
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1661tll c1661tlr (by decide +kernel) c1661tll_closed c1661tlr_closed
theorem c1661trl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661trl.values = true := by
  decide +kernel
theorem c1661trr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661trr.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1661trl c1661trr (by decide +kernel) c1661trl_closed c1661trr_closed
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 1160773217
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c03dcffc0c031003c733f003fc330f0000c030f00cfc03ff0
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce3c0cc30cecc33833ce33ff7303200ff4c3fd03ff4300e
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 2504645297
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0f1c3c4c3203303cc00c000cc033031
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cfcfccff303cf0f30fcc00f
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 3784693217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c330eccc38f033cc0c8300e303340ccd33337300e
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 3784773217
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c03dcffc0c031003c733f003fc330f0000c030f00cfc03ff0
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c33ce0ff38f03333ff7303200ff4c3fd03ff4300e
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 8904645257
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc32303bc33c0c40f100c030ccc330f1
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 8904645277
noncomputable def c1667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c33000c00c33030c30cc3c330000c00330c0cc0000c
noncomputable def c1667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf1033c70cf1333c4c0f1300c400f1c03c7c0f1
noncomputable def c1667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c1667tll c1667tlr
noncomputable def c1667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b00f20c03b300e000cb3032cf3c4fcf1ff3c400f2
noncomputable def c1667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf0033f00cf0c33cf0333cc3bf30e0c0cc300f
noncomputable def c1667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1667trl c1667trr
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1667t⟩
theorem c1667tll_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tll.values = true := by
  decide +kernel
theorem c1667tlr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tlr.values = true := by
  decide +kernel
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c1667tll c1667tlr (by decide +kernel) c1667tll_closed c1667tlr_closed
theorem c1667trl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667trl.values = true := by
  decide +kernel
theorem c1667trr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667trr.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1667trl c1667trr (by decide +kernel) c1667trl_closed c1667trr_closed
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 8904645377
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c83c32033c4ccf1cc0c8c031003c4030c000c0033030c30c0f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf0c33f30cf0333cf0330cccc330e0c03b300eccc38f333
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 8904645457
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cc0ef3c4c32f03b0f1c0c40f13cf00300cf333cfcf0cf1
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 8904645477
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cc0c433c00c0c3cf0f333c
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333fcf230cbc3233c8c0e
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 8904645557
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4c0f1f03c40cf1f0cf0c031000c0033c30cf000f1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33ff30e3c0cc30cfcc038330eff3c730320c038f30e
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 10184653217
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf333bc3330c830dcc34c0ecfc70f10fc703100c00f003c700d
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 10184773217
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f403f103fc4c0310ffc33ff0003c733f0cf3c033f0033c000300c3c330f00f3c00ff0
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33cf0330c33c33ce0c3383cce0ff3b303203ff4cffd00ff4c33d303f4ccfd30ff4300e
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 11464645217
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c30ecc3bc33c3c4c3200c303103c4c0e
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 21704645237
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccffc3c4c32303b3ccc0c40cc00c000c0f300f1
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 21704645497
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc32303bc33c0c40f100c03fccff30f1
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 22984693217
noncomputable def c1677tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa780149d87a9e0052760aa7d26c9a87a9ec9b26a0002d26c9a87a9f49b26a1ea7a62c9a8000ac9b26a0002a62c9a800000000600000326c1802a9e98b26a0aa7b26c9a8
noncomputable def c1677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5502937b153d40a4dec40554d937b10155164dec54f545937b153d5364dec40004d9361553ec000289405501316150000000ca040004d832810001164d8554f501317b1
noncomputable def c1677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1677tll c1677tlr
noncomputable def c1677trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b26c50e000b49b1439ea7800038253d40001f44aa28000382000a00014394f54d9363d01540a4d8f54f5459363d53d404c58f4055459363d0155364d8f54f5029363d
noncomputable def c1677trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa7800989f7a9e002627d4f380004837a9e005153945380004832a8a002627caa7d26c54e7a9f49b1538aa7b26c54e2a9e98b1539ea7a62c54e7a9ec9b1538aa7801454e
noncomputable def c1677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106547280710) c1677trl c1677trr
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818264637) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa02939b27164c098d26c64d898b00048000), (unpackWindows 7 3 5 0xf53caa7a9ea015455140028000), c1677t⟩
theorem c1677tll_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tll.values = true := by
  decide +kernel
theorem c1677tlr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tlr.values = true := by
  decide +kernel
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1677tll c1677tlr (by decide +kernel) c1677tll_closed c1677tlr_closed
theorem c1677trl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trl.values = true := by
  decide +kernel
theorem c1677trr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trr.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106547280710) c1677trl c1677trr (by decide +kernel) c1677trl_closed c1677trr_closed
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818264637) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 22984773217
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff103fc03ff0000c033f0ccfc33ff0
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fc3fce3c0cc30ffcc0c8300e30ff40ffd33ff433ce
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 24264693217
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf1ff3c43cf1f03c40cf1cf3c4c031003c4c330000c00330f0cc0c0f1
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3ffc3ce00f38c3ce3c0cc330e3cc38300ec03373032cc03bf30e
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 200997257
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33038ccef338032ffc400dc034c32
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 392997257
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03800330cbcf10034c0ec3c703103c40cc00c3030c330cf1
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 1032997257
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40cc00c00f0c3c30cc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b00d3fc7ff10034c32
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 393037257
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000dc3034c331300c4cc31003c4c0cc333300c30000c030300f0c0c3cc
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3030f038c0033300f3332cc3cb30320033700cdcf0c8300e
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 457037257
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4ccc00c00ccc330031
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc32003700d30c8c0e
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 521037257
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003400f100fc4000d303300031000c000f000330c031
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030c33800033000c000e000c83032cc0c8300e
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 1033037257
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc00330c0cc333300cf0000c000f00c3c03cf0
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0dc0034c00d0303403f1330c4cf31003c4000d
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecf0cb3f32ccfcb03cdc3c34cf0d00f373032
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33330cc3c3303cccc0330c3383cce000cc3033
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 1097037257
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033303800d30cbc0e33c40f1c3c70cc00c00ccc0c7cf1
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 1161037257
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4c3313333003cc000c003f030330c3cc
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccdc0334c0cd03337030dc00370c0d00c3400cd
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf2cc3c80cf20f3c800f2cc0cb3c32cccc830f2
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333330cc033330cccc0330f0380cce0cf380c33
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 393117257
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b2107667a874642107667a87484210bb97a8742b210bb97a87464210bb97a874015907667a87400005002eecb08769d002eecd0000ac0000781400000000001800000076668180ed3b400007814000acbb97a874
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2b3b4002ee5e5843b4002ee5e5000acbbb33ea1643b400017eb9843b400017eb90000005dd99950159000000b9d0000000003281000ac00000281ed3b40000028100000ccd03281a769000000b9d
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2324438287100020) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b21d002eea2e8421d002eea2e000050000060e0158500000382a768500000382000057666860e84210bbb33ee9643b405dd99f52b210bbb33ee96421005dcbee98421005dcbee964210bbb33ee9843b405dd99f5
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x6421dbbb33d538421dbbb33d536421d05dcbd538421d05dcbd532b21dbbb33d53000ac00017743ed3b4000177438769d00000a5e6421d05dd9a4e8421d05dd9a4e00000bbb334030159d05dcbd53
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23764152457806) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23708317826793) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x5dd900017bbb33002ee05dcb7666800000), (unpackWindows 15 4 5 0x8769d8421d6421d2b21d0159ded3b4843b4643b484210642102b21001590000ac0000500000), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2324438287100020) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23764152457806) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23708317826793) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 457117257
noncomputable def c1690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33313f330310cc43cc00c00ccc3333cc
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433dccf403d03c70f1cfc703d
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1690tll c1690tlr
noncomputable def c1690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef3c8ff2ffc8f320ff73fd30c8cf2
noncomputable def c1690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c33338fce030ccc3
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1690t⟩
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  decide +kernel
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 521117257
noncomputable def c1691tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccc300c4c0cc033330ccc333c03cf0000c00cf0c33c33cf0
noncomputable def c1691tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f103fc703f130fc433f1c33c4ccf1c03c4c0f1033c403f1
noncomputable def c1691tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1691tlll c1691tllr
noncomputable def c1691tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3d33cf4c33df0cf40f3df00f4033d33fc7003d300f7033d
noncomputable def c1691tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccb303200ccb0332c0ff4c3fd303f4ccfd00ff4cffd
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c1691tlrl c1691tlrr
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1691tll c1691tlr
noncomputable def c1691trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030e30c38300ecc038030e33cc83f32cccc80f32c3ccb3f32
noncomputable def c1691trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33830cecc338f0ce33c383f0eccc380f0ec3c3b3f0e
noncomputable def c1691trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1691trll c1691trlr
noncomputable def c1691trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3c330c30c3cc30cf0c30ff3b3fce3f33833ceccf38c0c3
noncomputable def c1691trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fc333f0c3fc30cf0f33c30f30f3cc33f30c0fc3
noncomputable def c1691trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c1691trrl c1691trrr
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1691t⟩
theorem c1691tlll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlll.values = true := by
  decide +kernel
theorem c1691tllr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tllr.values = true := by
  decide +kernel
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1691tlll c1691tllr (by decide +kernel) c1691tlll_closed c1691tllr_closed
theorem c1691tlrl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlrl.values = true := by
  decide +kernel
theorem c1691tlrr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlrr.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c1691tlrl c1691tlrr (by decide +kernel) c1691tlrl_closed c1691tlrr_closed
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trll.values = true := by
  decide +kernel
theorem c1691trlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trlr.values = true := by
  decide +kernel
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1691trll c1691trlr (by decide +kernel) c1691trll_closed c1691trlr_closed
theorem c1691trrl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trrl.values = true := by
  decide +kernel
theorem c1691trrr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trrr.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c1691trrl c1691trrr (by decide +kernel) c1691trrl_closed c1691trrr_closed
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 1033117257
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff400f103fc7003d303300fcc000c033f003fc0c031
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff30c03833ce03ff4cffdcc0c83fce
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 1161117257
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff40ffdc00f4c0fd00ff4c031003c4c0cc000c00ff003f300ff1
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce303cc33f30c03833cecc0c833f203fc80fce
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 3848973297
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40cc00c00f0c3c30cc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038ccef3380323fc7ff1c034c32
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 3849013297
noncomputable def c1695tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa858012ba08a16004ae80002caeeba02a232bbae82288caeeba0000aebbae80a88baeeba0000000006000003aee1800150001d852288baeeba0
noncomputable def c1695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5400f95b1445003e56c50b4000091d0150095dcb5114025772d0000000ca040005dc32812a18001f3422860007cd001500000a040005dd7715
noncomputable def c1695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173599843908) c1695tll c1695tlr
noncomputable def c1695trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040e000aebb9038a8280003828a220000e090ca00003820151775dd151145dd77454451775e2e405402578b94450095e2e511400008c9
noncomputable def c1695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a18000287ca8580074668a16001d198a860000a1f8a232bb9178a88801245e2a22ebb917a288baee45e2a232bb917a288801245e
noncomputable def c1695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749659150) c1695trl c1695trr
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22646978745) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95eeeb801295dcebb80038000), (unpackWindows 10 3 5 0x228895118a185432285950b445002a00028000), c1695t⟩
theorem c1695tll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tll.values = true := by
  decide +kernel
theorem c1695tlr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlr.values = true := by
  decide +kernel
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173599843908) c1695tll c1695tlr (by decide +kernel) c1695tll_closed c1695tlr_closed
theorem c1695trl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trl.values = true := by
  decide +kernel
theorem c1695trr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trr.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749659150) c1695trl c1695trr (by decide +kernel) c1695trl_closed c1695trr_closed
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22646978745) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 5512965297
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f303bcf130cbc0ec3c703103c40cc00c3030c330cf1
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 7688965297
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e003cc3233c7cf1303b03103c40cc00c3030c3330f1
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 10248973297
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1c0c40f10fc7cf003330f000c00f033c30cc
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33800f30c8c0e333bfcd00cb3cdc0343cd3f37032
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 10249013297
noncomputable def c1699tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303303cf0cf3c030f00fcc33f30cc3c3333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334c30d33c34c00d333c4c3f133034c0f133cc400f1330c4c3cc33f30c03130cc40cf1
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1699tll c1699tlr
noncomputable def c1699trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03b3cf2ccfcb3f32cccc8cf32cc3cb3c32cc0c8cc3230f340ccd3333403cd300c8c332
noncomputable def c1699trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303cfc033f0ccfc0c3f000fc303f0f0fcc3383f0ecfc38330e0f03b3c0eccc3b3cce
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1699t⟩
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  decide +kernel
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trl.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trr.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 10249077297
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003c30cfcc0c8300e00c3800f100ff4c0cc000c030f0300c4c032
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 12616965297
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00ff038c32303803333c40f1c3c70cc00c00ccc0c7cf1
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 14089013297
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1f03c40cf1c03c4c031003c4c0f130330c330f0cc00330000c03030c0cc3c0cc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3cc3bf30e0cc38300ecc03b330ec0337fcf1003373cf1f33c43cf13f3c73032
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 14089029297
noncomputable def c1703tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x32a01ea3200006a59614000a3d2ee800caaeee8c800011d2c6000540007614000000006010ca80001800001771c6000003a59614
noncomputable def c1703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x543a3a92d0001a5ddc540542eee91d015001ea4b400038e3281032ba8ea32005400002810000000ca040006963281
noncomputable def c1703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54419237064) c1703tll c1703tlr
noncomputable def c1703trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb1d2d038002800040e000b771d0380028f4b40e00191d47554a8280003822a18000f5540065dd1d5500183d475540002eee382
noncomputable def c1703trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64752ae72a180002a7c0065dd2ae700183d4ab9c0003a3a5b2000a3d4b288002c752ca2015001e96c80006a3a5b2
noncomputable def c1703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769469602) c1703trl c1703trr
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22659967277) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xd474e8e803d69778ea43d4aee947511ea37745777474b1e97771c0018000), (unpackWindows 5 3 5 0x150c001802a00028000), c1703t⟩
theorem c1703tll_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tll.values = true := by
  decide +kernel
theorem c1703tlr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tlr.values = true := by
  decide +kernel
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54419237064) c1703tll c1703tlr (by decide +kernel) c1703tll_closed c1703tlr_closed
theorem c1703trl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703trl.values = true := by
  decide +kernel
theorem c1703trr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703trr.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769469602) c1703trl c1703trr (by decide +kernel) c1703trl_closed c1703trr_closed
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22659967277) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 14089101297
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c33303100c0c3003300f1
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0e333bccec3f4c32ffc703d03f4c0e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
