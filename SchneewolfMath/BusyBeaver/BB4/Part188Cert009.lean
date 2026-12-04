import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c1285M : Machine 4 := unpackMachine4 14464719257
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1aa6806f7e0329a37bdf80066bf12444329a000df80ca6806f7e00000fc4a2600030f12b3400000000601aa68000180019a00010300033f12b34
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x653defc353354f7bf0d4065006fc35019437bf0d4cd50defc350000000ca040006251281329af7bdf81aa6bdef7e033500000a04cd50003c35
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1831415511008) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33f1555a33540001a5c0668005522019afc554880030f1555a01acf7e2b240000065302335037e2b2406b0df8ac93350f7e2b240004a25302
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3354f7e1b5c0650df86d7335437e1b5c0653df86d7000cf7e24ac066bdf892b000d8945a5c066807892b000c37e24ac06500786d7
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320343) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28723088073) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1efc0df800f0fc4b128bdef1bde01bc0018000), (unpackWindows 5 3 5 0xcd335403280030000), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1831415511008) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320343) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28723088073) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14528719257
noncomputable def c1286tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c1286tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ccf030330cccc33300cccfc33ff00c0303c0c
noncomputable def c1286tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1286tlll c1286tllr
noncomputable def c1286tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331300c40c31330c73fcccc3333cccccf300031
noncomputable def c1286tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d00034c00d03034c3f1003c4c0f1333c4cff1
noncomputable def c1286tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1286tlrl c1286tlrr
noncomputable def c1286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c1286tll c1286tlr
noncomputable def c1286trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c230f34cfcd003080ccd33c3400cd30334cccd
noncomputable def c1286trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030ff0b3fc20000c33c20f30b3cc200f0b33c2
noncomputable def c1286trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1286trll c1286trlr
noncomputable def c1286trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0fc0f3f03000fc33030f00f3c0300c0f3303
noncomputable def c1286trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffc00ff330fcc33f33cfcc0ff
noncomputable def c1286trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3135) c1286trrl c1286trrr
noncomputable def c1286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1286trl c1286trr
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1286t⟩
theorem c1286tlll_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tlll.values = true := by
  decide +kernel
theorem c1286tllr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tllr.values = true := by
  decide +kernel
theorem c1286tll_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1286tlll c1286tllr (by decide +kernel) c1286tlll_closed c1286tllr_closed
theorem c1286tlrl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tlrl.values = true := by
  decide +kernel
theorem c1286tlrr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tlrr.values = true := by
  decide +kernel
theorem c1286tlr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1286tlrl c1286tlrr (by decide +kernel) c1286tlrl_closed c1286tlrr_closed
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c1286tll c1286tlr (by decide +kernel) c1286tll_closed c1286tlr_closed
theorem c1286trll_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trll.values = true := by
  decide +kernel
theorem c1286trlr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trlr.values = true := by
  decide +kernel
theorem c1286trl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1286trll c1286trlr (by decide +kernel) c1286trll_closed c1286trlr_closed
theorem c1286trrl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trrl.values = true := by
  decide +kernel
theorem c1286trrr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trrr.values = true := by
  decide +kernel
theorem c1286trr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3135) c1286trrl c1286trrr (by decide +kernel) c1286trrl_closed c1286trrr_closed
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1286trl c1286trr (by decide +kernel) c1286trl_closed c1286trr_closed
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 14912719257
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080cdc334cc2c0c40f100c0c3030330f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fff33c0fc0ff0ccf333cf08fc2ff08f33
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 15104719257
noncomputable def c1288tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ccfc030f0cc3c00cf0cccc33f30000c33030cf0c000f0
noncomputable def c1288tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cc0c3303f0ccfc3000cccf030330c0c033300c0f033330c
noncomputable def c1288tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1288tlll c1288tllr
noncomputable def c1288tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3130cc43fcccff30c031cf33033cc03330cccc0f33333cc
noncomputable def c1288tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0dc3034000dc0034c00d00fc4c3f1003c4c0f1333c4cff1
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1288tlrl c1288tlrr
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1288tll c1288tlr
noncomputable def c1288trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f34c0cd3333403cd03c370f0d00c37030d30c34cf0d
noncomputable def c1288trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33300cc0fc20ff0b3fc200f0833c2cc3083cc2cf30b33c2
noncomputable def c1288trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1288trll c1288trlr
noncomputable def c1288trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33300ff333303ccc3f330f0cf3c33cc0cc0c33330cc3333
noncomputable def c1288trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff303fc0cff30cfccf3f003fcccff
noncomputable def c1288trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52287) c1288trrl c1288trrr
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1288t⟩
theorem c1288tlll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlll.values = true := by
  decide +kernel
theorem c1288tllr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tllr.values = true := by
  decide +kernel
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1288tlll c1288tllr (by decide +kernel) c1288tlll_closed c1288tllr_closed
theorem c1288tlrl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlrl.values = true := by
  decide +kernel
theorem c1288tlrr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlrr.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1288tlrl c1288tlrr (by decide +kernel) c1288tlrl_closed c1288tlrr_closed
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trll.values = true := by
  decide +kernel
theorem c1288trlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trlr.values = true := by
  decide +kernel
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1288trll c1288trlr (by decide +kernel) c1288trll_closed c1288trlr_closed
theorem c1288trrl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trrl.values = true := by
  decide +kernel
theorem c1288trrr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trrr.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52287) c1288trrl c1288trrr (by decide +kernel) c1288trrl_closed c1288trrr_closed
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 15168719257
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd033340cf1003c4c0f1333c4330cccc30300c000c33030cc030c031
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fc00ffcccccc03f303ff33c200ccc03c20c30b30c20cf083333
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 14109543257
noncomputable def c1290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7031f0c7cf000c0c3033c0c0c
noncomputable def c1290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd30f7c3d03f4cfd
noncomputable def c1290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1290tll c1290tlr
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fff3f03ff33fc0fc33f3cfccce3f0bfc20f0bffd330bcc2cf0bcce
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tll_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tll.values = true := by
  decide +kernel
theorem c1290tlr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tlr.values = true := by
  decide +kernel
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1290tll c1290tlr (by decide +kernel) c1290tll_closed c1290tlr_closed
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 14087151257
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c2303b0fdc3c40fdc0c403030c0c0c03c4cc2
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 14099951257
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703103c70f1c030c0c00c0c300030031
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08c0e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 14109551257
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc0e0f0b3c23f0803f
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 14115951257
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd303303100c0c30f0c00f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3ec0fc0ff3f0bfc2f3083c2cf08c3e
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 14135151257
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c230fb0fdc3c40fdc0c403030c0c0c03c4cc2
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 14138351257
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c3c40fdc3f703100c0c3030300f1
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fc0fecf08fc230fb0fe
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 14141551257
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c230fb0fdc3c40fdc0c403030c0c0c03c4cc2
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 14080759257
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd303303100c0c30f0c00f1
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0ff3f0bfc2f3083c2cf0b03f
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 14080775257
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103fc43fcc0c33033cc300c40ff00ffc030f0000c330300cfc0300c
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03f08c03f003fccffd0c308c3fd303f403fd03ff403c2
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 14080791257
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffcf08cc20f08fc203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 14464799257
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c330c031003c4030c000c330300c0300f0c
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0cf0cc03f003fc0fc2303f430c200f0830c3
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 14528799257
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cccc3333ccc0fc30330cccc333f0c0c03033f00ffc030f0000c330300f3c3300c
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfd33cf4c0fd30cf4c03d00cf40f3d30fc4c0f1333c40f31300c40331003c4cff1
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc3cc30c0cc3cff0b33c20ff0830c300f0b30c203308cffd30ff40ffd0c30833c2
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff033fc00ff303fcccff00cff3fc3300fc0fc30cf0f33c30ff0c0f3f
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 15104799257
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd300f400fd003c43fcc300c40ff10cf3030cc00f300ff0000c330300c0300fcc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff003fc03ff0ffcc33f303fccc03f0c3cc03c203f08cffd30ff40ffd0c30803f3
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 15168799257
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff4c03d003c40ff1303f433cc0ff30300c000c330300c330c031
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0ffccc03f003fc30f30cfcc03c233ff430c203f080ff3
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 14144647277
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f08003c3c700200c0c0c03c43c2
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 14208655277
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0f103370cd303003100c0c3000300f1
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff000c03f03ff3c2030b0c20f08fc2
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 14208663277
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff000c03f03ff3c2030b0c20f08fc2
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 14208679277
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc33403100c0c3030300f1
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08003
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 14208711277
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203370cd00080f1c3c4c0c00c0c3000c400d
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff030f0c300ff3c23f0b0c23c080c20f08003
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 14208719277
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080cdc33700200c40f100c0c3030330f1
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf0300fc0ff000c3030f0b3c23f0b303
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 14208735277
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40fdc3f403100c0c3030300f1
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08003
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 14208759277
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f700203f70fd33f403103c7c3000c0c3030330f1
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03f30ffc3f3f0bfc2c3083c2cf08003
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 14208791277
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40fdc3f403100c0c3030300f1
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08003
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 14208799277
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f700200c40f100c0c3030330f1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc300fc0ff000c3c30f0b3c23f0b3c3
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 14272647277
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcf08fc2000c002c0080f100c0c0cc3c43c2
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 14336647277
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f08003c3c700200c0c0c03c43c2
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 14467847277
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0f133c40cc00c303030300f1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc00303fc3cecf08fc2003b3ce
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 14474247277
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c4002c0080f100c303030330f1
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc00303fc3ce3f0800e033b3ce
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 14477447277
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff000c0ff0f3b3c23f0b3cec00b0f133c4c0c00c303003c43c2
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 14483847277
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf545b68c8549e0021510067c5b6544549f16d95124f5000889800000000600067800050c33d4002226000045b6898
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x549edb45aa552781116a9019edb45aa400036d128133d400223424f500088d00000000ca0406781116a9
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539740948680) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33d488b65680035a2db3e7aa568b6cf8003222db3e00000194c080005a2530293d40002889ea9222db3e
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aa4db45edc00336d17977aa40445eddeaa000040333d568b656a4f55a2d95a7a8c000100c0030003797
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539703687514) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890400408322) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b6cdb44088da2d445a00200018000), (unpackWindows 7 3 5 0xf54952780cf93d467a80030000), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539740948680) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539703687514) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890400408322) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 14490247277
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb3d516d2321567c5b4544000116d2320cf545b48c8b3d40022261567800854400000000600067800050c33d40022260067c5b4544
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14894c09567b6916a933d40000c080000065302019e0445aa556781116a9b3d4002236000000032810000da44a04067b6916a9
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890400442584) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33d516e256acf5222db5233d548b6d4acf5522db52000d48b70f9eab522dc3eb3d40002c88003222dc3e7aac88b70f8cf5222db52
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7aa548b698c009222da637aa488b698c009522da63000cda45e5deab01117b77a8c000100deab0000403000c000de5deab36917b7
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089496770906) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73107738) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b68da44088d22d445a00200018000), (unpackWindows 7 3 5 0xf55956780cfb3d467a80030000), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890400442584) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089496770906) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73107738) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 14493447277
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67b6916a933d40000c0800000032810001890ca0406781116a9019edc49430cf50008898000000006000003712180019e0001430cf545b48d8
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7aad48b698c0036243797000116e246deab222da6333d516e2d29ea3000040300012194c08003222dc3e000d48b70f80030003797
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x116e22da37126d220446916a22d0011890c0018000), (unpackWindows 4 3 5 0x19e67a80030000), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 14509447277
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08cf1f3c7002f0300f100c303030330f1
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3ffbffeff083fecff8003
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 14519047277
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc700233c43f1cfc4fcc03c4c0c00c303033330f1
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc00303ff0ffc3f83fecf08fc2c0fb3fe
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 14528655277
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cd303003100c0c300033031
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc00300ff03f0f0b3c2030b0c23308fc2
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 14528663277
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc00b0f100340cd00c703100c0c3030300f1
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08003
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 14528679277
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f103370cd00c703100c0c3030300f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08003
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 14528719277
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf60015b3d000d2b56cf4cf5000889900012b48a0400056d2281000d5b4acf406782b6ac8019f6adab21ec78000aa000000000600067800050c019f695ab200000003281
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e0ada4cccf600087c7000d5b49e5c0005a5691b00016ada46dea30000403000c000de5c0005a4530233d40000c080000065302019e04458a80034ad2797
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896359229) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16ad815b5a56adab2b5400ad6d295a400200018000), (unpackWindows 5 3 5 0xcf33d867a80030000), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896359229) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 14528735277
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f103f70fd00c703100c0c3030300f1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08003
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 14528759277
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0080c233f40fdc3f7cfd03c4031c0c7c3000c0c3030330f1
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc3f00ff03ff0fcfc2ff083c2330bcc2cf08003
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 14528791277
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f103f70fd00c703100c0c3030300f1
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08003
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 14528799277
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf60015bbd000d2bd6ef4cf5000889900012bc8a0400056f2281000d5bcaef406782b7ac8019f7adeb21ec78000aa000000000600067800050c019f795eb200000003281
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e0ade4cccf600087c7000d5bc9e5c0005e5791b00017ade46dea30000403000c000de5c0005e4530233d40000c080000065302019e04458a80034af2797
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896490429) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17adc15bde57adeb2bd400ad6f295e400200018000), (unpackWindows 5 3 5 0xcf33d867a80030000), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896490429) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 14592647277
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcf08fc2000c002c0080f100c0c0cc3c43c2
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 14656655277
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400230300f100c0c3000330f1
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff003cf08fc2000cc03
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 14656663277
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030800d03370cd00c40f100c0c3030330f1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff000f0030f0b3c23f08c03
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 14656679277
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203370cdc0080f100c0c3030330f1
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc033f08003c00c03f
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 14656703277
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd00f34033103cc400f10cfc03ff0000c030300c3c0300c
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc003f00cfc0f3fc000cc003300080cc200f083003
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 14656711277
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c20000c030230008cc0230c083c0c003c43c30000c030300c03000cd
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f003fc00c3c0c0cc303c030ccc030f00c0c033000c3003c300c0303
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 14656719277
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf08000330008cc0230c083c0c003c43c30000c030300c03000cd
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ffc0c0cc303c030ccc030f00c0c033000c3003c300c0303
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 14656735277
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdc0080f100c0c3030330f1
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc033f08003c00c03f
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 14656759277
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0083c2c3f4cfdf3f40f1c3c7c3000c0c3030300fd
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0fcc3ff0fcc03f00c0033f0bfc2c00c03f
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 14656791277
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdc0080f100c0c3030330f1
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc033f08003c00c03f
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 14656799277
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c000ccf0230008cc0200f083c0c003c43c30000c030300c03000fd
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ff33c0c03c3c0f0c3c0303c0f0c030c00c0c033300f0f03
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 14784655277
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303ff3c2c0083c23f0b0cdc3c40cd303003030c000c03c4002
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 14784663277
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cc03f03ff3c2030b0c20f08fc2
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 14784679277
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00fc0ff3f083c2cf08033c3370f10334c0c00c0c3003c7002
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 14784711277
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cdc0080f100c0c3030330f1
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcfc23c083c2cf08033
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 14784719277
noncomputable def c1348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f3703cd30f3400cd0c03000f1c03c700cd
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1348tll c1348tlr
noncomputable def c1348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033330f0b003300ccc03c233f343fcd3000b03c2
noncomputable def c1348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff0f3f003fc3f3303ccf0f3333ccc0f3f
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c1348t⟩
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tll.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlr.values = true := by
  decide +kernel
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trl.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trr.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 14784735277
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08033c3f70f103f4c0c00c0c3003c7002
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 14784759277
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30300f100c0c30f0c30f1
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ffc3f03fffc20f0b3c23f08033
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 14784791277
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08033c3f70f103f4c0c00c0c3003c7002
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 14851847277
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fc0cecf08fc2c33b002c3c400230c40300030c0c03c43c2
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 14858247277
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fc0ce3f0800ec3383c2000b00203c40303030c31c3c73c2
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 14883847277
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc3f8fc203f80330f0b0f1c008c3100c0c0c03c73c2
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 14890247277
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c00bc020f080f100c0c0c30c70f1
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303ff0feff08c3e03f8033
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 14903047277
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc700233c43f1cfc4c3103c4ccc00c0c0c3f330f1
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff00cc0ffc3ff0fe0ffb03ecf08fc203fb3fe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 14906247277
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc3f8fc203f80330f0b0f1c008c3100c0c0c03c73c2
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 14912647277
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc033cf08fc2c0cf00230080f100c0c0cc3c43c2
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 14976647277
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30cffc200cfc33cf0b0020f080f100c0c0cc3c4fc2
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 15107847277
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x2cfc4ff1c3c4fcc03c43f13330c0c03330f000c00f000303cc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3ce00cf0ffc33b00e0338fc20f0b3c200383ce
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 15114247277
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c00b3f1c3c43f13fc4ccc3f330f000c00f030300f1
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcf38033c3fc0cec33800ecf08fc2c0383ce
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 15117447277
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff00ffc0fce00f08c00ec00cc00f10cfc4300c000c0c0f00c330c002
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 15133447277
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15194c08d15000030200000194c0800059f32810000000ca040006aa328101a204cdaa40036acfc4400016b3e6600035acfc4401a2dd5543000000001800000dd54600068800050c34540026660068dacf54c
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdab59f8c068b7567ab000d6b59f8c0004dbaa9b000daa8e25c00359f389701a36b59eae2a30000483000c99b7518d154dbab5601b1ab5acf8d155ad6b3e01b16b5acf8d156ad6b3e01b0dd5acf80030003897
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65426178) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4dba6eadab5ad6b3755b3e604ced67a66d0013aa8c0018000), (unpackWindows 4 3 5 0x1a268a80030000), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65426178) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 15139847277
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccffec00ccc0fe3000803c203ff833f1ccf3000f1cc0300030303c0300c0cf3333f1
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 15149447277
noncomputable def c1365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccc0330c0ccf0330300c000c0c0f0f03c000cc
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f08c00200f08f3f1003c700f10cfc7f3f1
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1365tll c1365tlr
noncomputable def c1365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffb0ffe0fffbc03ef0f08003ec00f80ffe
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffc00ffc00cc3033cc0cf00ff
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c1365t⟩
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tll.values = true := by
  decide +kernel
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365trl.values = true := by
  decide +kernel
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 15159047277
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff1c3c4cf10fc4ccc3f330f000c00f030300f1
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff00cc0ffc3ff0fe0ff8fc20f0b3c2c0fb3fe
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 15162247277
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21be000030200000194c0b70d81377f10000000ca0406a81377a935540000c0b70d8000e24063604de4f0d550009b980000000060006a800050c86f80026e6378d813793c
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc26efdffc6f09bbf7fc0030003a97aa8c000120f7c30000483c6e000276dc00326effd6c6e40025b7818d812d84a063777ff10b78dddffc42de3604b612b1b826effee
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98565146) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1374dde00240018000), (unpackWindows 11 3 5 0x10df378d831bdc378de000c00d5c6e06aa80030000), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98565146) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 15165447277
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc23000803c20cfc43fcc003c40ff10cf3030cc00f300ff0000c0c0f00c0300fcc
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff003fc03ff03fcc03f30cfcc3ff3c00cc0ffe33ff803fe003f8c0fe30ff830f3
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 15168647277
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f08033c3c700200c0c0c03c43c2
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 15232655277
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc334c0c00c0c3000300f1
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cc03f03ff3c2030b0c20f08fc2
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 15232663277
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cc03f03ff3c2030b0c20f08fc2
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 15232679277
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3340f100c0c3030330f1
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 15232711277
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0cdc00830203c70f100c0c3030300cd
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff3f08033c3083c2cf080f3
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 15232735277
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080fdc3f40f100c0c3030330f1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 15232759277
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0080fdc3f4cfd30300f100c0c30f0c30f1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03f30ffc3f3f0bfc2c3083c2cf08033
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 15232791277
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080fdc3f40f100c0c3030330f1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 15299847277
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xecf08fc2c00b0f100083c23f30ccc0f30c0c00c000c03300f1
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3f33fcf0ffc3cc03303cc3ce033b0cecf383f3
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 15306247277
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec03b3c2c0083c23f080f1c3c4ccc00c0c0c3f30002
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3fc0f3c3cf3cec3383ce00cc3f3
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 15322247277
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2c0383c23008f02cf080f1c3c4ccc00c0c0c3f33002
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3ff0f333cf033cf3803303cc3f3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 15331847277
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffc00ff03ffc33f3c00ccc0f3ccfcc03c2003c4c0020cf3000300c033300cccf30c0fe
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 15338247277
noncomputable def c1381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f1c3c7002f330fcc00c0c0c3333fcc
noncomputable def c1381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30fbc3ec3fbfc20f0b3c23f0b03e
noncomputable def c1381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1381tll c1381tlr
noncomputable def c1381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc033cff8ffefffb033
noncomputable def c1381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ffcfccff3ffcf0ff
noncomputable def c1381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1381trl c1381trr
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1381t⟩
theorem c1381tll_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tll.values = true := by
  decide +kernel
theorem c1381tlr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tlr.values = true := by
  decide +kernel
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1381tll c1381tlr (by decide +kernel) c1381tll_closed c1381tlr_closed
theorem c1381trl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381trl.values = true := by
  decide +kernel
theorem c1381trr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381trr.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1381trl c1381trr (by decide +kernel) c1381trl_closed c1381trr_closed
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 15351047277
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2c00b3f13fc43c233c40f1c3c4ccc00c0c0c3f303f1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3fc0f3c3cf3fec3f83fe00cc3f3
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 15354247277
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c2003c4c00200f0833cc000c0300ccc03333cc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff003fcc0ff03ffc33f3303fb0033303cf33f3
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 15357447277
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fb0fe0f0b3c23f080f1c3c4ccc00c0c0c3f33002
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcff303ff0ff33cc3f300cc0f3c3cf3f3
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 14144647297
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc2c00c0ffc3c43c200c0c0c03c73c2
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 14208655297
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334c0c00c0c300030031
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf08003
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 14208711297
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc0800203370cdc0080f1c3c4c0c00c0c3000c400d
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff030f0c300fcfc2000c3c2030b0c2cf0b003
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 14208791297
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf0b003
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 14272647297
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f08003c00c0020f080f100c0c0cc3c73c2
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 14336647297
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc2000f003c3c43c200c0c0c03c73c2
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 14464655297
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2000f00330300f100c0c3000300cd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 14464663297
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03083c2c00c0f10034c0c00c0c3000c40cd
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 14464679297
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0b00300fc0f100c0c3030300cd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 14464695297
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c303ff00303343c2cc0cc0c3c3033000c0c303cc00f1
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 14464703297
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030033103cc433f0000c030300c3c03ff0
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f03cfc03c200f340fcd03308c003
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 14464711297
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff030f0c3c00c3020f0b30303c4c0c3c3033000c0c303cc00cd
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 14464719297
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c303fc3030f0b003cc0cf0c03c4f3000c0c3030300cd
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 14464735297
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c00c0f100c0c3030300fd
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 14464759297
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f03ff003f3f43c230fc0f103f7c3000c0c303030cfd
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
