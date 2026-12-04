import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4276M : Machine 4 := unpackMachine4 10660477217
noncomputable def c4276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dffc003103c7f3000c3c300cc3cf0
noncomputable def c4276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e030cf023ff4c020c08c3e
noncomputable def c4276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4276tl c4276tr
noncomputable def c4276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4276t⟩
theorem c4276tl_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276tl.values = true := by
  decide +kernel
theorem c4276tr_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276tr.values = true := by
  decide +kernel
theorem c4276t_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4276tl c4276tr (by decide +kernel) c4276tl_closed c4276tr_closed
noncomputable def c4276 : VerifiedNonhalting4 := ⟨c4276M,
  GhostNGram.check_neverHalts c4276M c4276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4276t_closed)⟩
noncomputable def c4277M : Machine 4 := unpackMachine4 11108477217
noncomputable def c4277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c7cf000c3c30fcc3ff0
noncomputable def c4277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e03ccf023ff4c020c08c3e
noncomputable def c4277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4277tl c4277tr
noncomputable def c4277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4277t⟩
theorem c4277tl_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277tl.values = true := by
  decide +kernel
theorem c4277tr_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277tr.values = true := by
  decide +kernel
theorem c4277t_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4277tl c4277tr (by decide +kernel) c4277tl_closed c4277tr_closed
noncomputable def c4277 : VerifiedNonhalting4 := ⟨c4277M,
  GhostNGram.check_neverHalts c4277M c4277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4277t_closed)⟩
noncomputable def c4278M : Machine 4 := unpackMachine4 11428477217
noncomputable def c4278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33f433103c403df3c3ff000c3c30fcc0031
noncomputable def c4278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e3cf80f333083c230083023c08fc2
noncomputable def c4278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4278tl c4278tr
noncomputable def c4278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4278t⟩
theorem c4278tl_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278tl.values = true := by
  decide +kernel
theorem c4278tr_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278tr.values = true := by
  decide +kernel
theorem c4278t_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4278tl c4278tr (by decide +kernel) c4278tl_closed c4278tr_closed
noncomputable def c4278 : VerifiedNonhalting4 := ⟨c4278M,
  GhostNGram.check_neverHalts c4278M c4278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4278t_closed)⟩
noncomputable def c4279M : Machine 4 := unpackMachine4 10276637217
noncomputable def c4279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f3c3023ff400230fbff003c7f3000c3c30f3c0cfd
noncomputable def c4279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4279t⟩
theorem c4279t_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279t.values = true := by
  decide +kernel
noncomputable def c4279 : VerifiedNonhalting4 := ⟨c4279M,
  GhostNGram.check_neverHalts c4279M c4279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4279t_closed)⟩
noncomputable def c4280M : Machine 4 := unpackMachine4 10340797217
noncomputable def c4280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf30f8ffd0c08f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4280t⟩
theorem c4280t_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280t.values = true := by
  decide +kernel
noncomputable def c4280 : VerifiedNonhalting4 := ⟨c4280M,
  GhostNGram.check_neverHalts c4280M c4280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4280t_closed)⟩
noncomputable def c4281M : Machine 4 := unpackMachine4 10404797217
noncomputable def c4281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd000833103c4cfdf3c3ff000c3c30fcc0031
noncomputable def c4281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c30f3f08c3e0c08f023308f3e
noncomputable def c4281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4281tl c4281tr
noncomputable def c4281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4281t⟩
theorem c4281tl_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281tl.values = true := by
  decide +kernel
theorem c4281tr_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281tr.values = true := by
  decide +kernel
theorem c4281t_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4281tl c4281tr (by decide +kernel) c4281tl_closed c4281tr_closed
noncomputable def c4281 : VerifiedNonhalting4 := ⟨c4281M,
  GhostNGram.check_neverHalts c4281M c4281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4281t_closed)⟩
noncomputable def c4282M : Machine 4 := unpackMachine4 10468797217
noncomputable def c4282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf30f80020c08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4282t⟩
theorem c4282t_closed : every (GhostNGram.checkLocal c4282M c4282S 1) c4282t.values = true := by
  decide +kernel
noncomputable def c4282 : VerifiedNonhalting4 := ⟨c4282M,
  GhostNGram.check_neverHalts c4282M c4282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4282t_closed)⟩
noncomputable def c4283M : Machine 4 := unpackMachine4 10660797217
noncomputable def c4283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cc3e3ff43023cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4283t⟩
theorem c4283t_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283t.values = true := by
  decide +kernel
noncomputable def c4283 : VerifiedNonhalting4 := ⟨c4283M,
  GhostNGram.check_neverHalts c4283M c4283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4283t_closed)⟩
noncomputable def c4284M : Machine 4 := unpackMachine4 11044797217
noncomputable def c4284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd3ff40f130c4f3103f7f30f3c3c3000c0c303cc3ff0
noncomputable def c4284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c3cf00cc3f3303c03e30fbcc20c0bf02ff08f3e
noncomputable def c4284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4284tl c4284tr
noncomputable def c4284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4284t⟩
theorem c4284tl_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284tl.values = true := by
  decide +kernel
theorem c4284tr_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284tr.values = true := by
  decide +kernel
theorem c4284t_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4284tl c4284tr (by decide +kernel) c4284tl_closed c4284tr_closed
noncomputable def c4284 : VerifiedNonhalting4 := ⟨c4284M,
  GhostNGram.check_neverHalts c4284M c4284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4284t_closed)⟩
noncomputable def c4285M : Machine 4 := unpackMachine4 11108797217
noncomputable def c4285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c4285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c033003cc3e30083023c08f3e
noncomputable def c4285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c4285tl c4285tr
noncomputable def c4285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4285t⟩
theorem c4285tl_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285tl.values = true := by
  decide +kernel
theorem c4285tr_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285tr.values = true := by
  decide +kernel
theorem c4285t_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c4285tl c4285tr (by decide +kernel) c4285tl_closed c4285tr_closed
noncomputable def c4285 : VerifiedNonhalting4 := ⟨c4285M,
  GhostNGram.check_neverHalts c4285M c4285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4285t_closed)⟩
noncomputable def c4286M : Machine 4 := unpackMachine4 11364797217
noncomputable def c4286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3cc3e3ff43023cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4286t⟩
theorem c4286t_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286t.values = true := by
  decide +kernel
noncomputable def c4286 : VerifiedNonhalting4 := ⟨c4286M,
  GhostNGram.check_neverHalts c4286M c4286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4286t_closed)⟩
noncomputable def c4287M : Machine 4 := unpackMachine4 11428797217
noncomputable def c4287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf00cc33330f83020308f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4287t⟩
theorem c4287t_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287t.values = true := by
  decide +kernel
noncomputable def c4287 : VerifiedNonhalting4 := ⟨c4287M,
  GhostNGram.check_neverHalts c4287M c4287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4287t_closed)⟩
noncomputable def c4288M : Machine 4 := unpackMachine4 10661117217
noncomputable def c4288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c4288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0f0c33233f43fd3ff4c3e
noncomputable def c4288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4288tl c4288tr
noncomputable def c4288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4288t⟩
theorem c4288tl_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tl.values = true := by
  decide +kernel
theorem c4288tr_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tr.values = true := by
  decide +kernel
theorem c4288t_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4288tl c4288tr (by decide +kernel) c4288tl_closed c4288tr_closed
noncomputable def c4288 : VerifiedNonhalting4 := ⟨c4288M,
  GhostNGram.check_neverHalts c4288M c4288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4288t_closed)⟩
noncomputable def c4289M : Machine 4 := unpackMachine4 10277277257
noncomputable def c4289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f10cfc7f3f1f00c4f031000c0f030fc033f031
noncomputable def c4289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3cf0fefc3f803cf3fccbff32cc0cbf03203cc8303e
noncomputable def c4289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4289tl c4289tr
noncomputable def c4289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4289t⟩
theorem c4289tl_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289tl.values = true := by
  decide +kernel
theorem c4289tr_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289tr.values = true := by
  decide +kernel
theorem c4289t_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4289tl c4289tr (by decide +kernel) c4289tl_closed c4289tr_closed
noncomputable def c4289 : VerifiedNonhalting4 := ⟨c4289M,
  GhostNGram.check_neverHalts c4289M c4289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4289t_closed)⟩
noncomputable def c4290M : Machine 4 := unpackMachine4 10277277277
noncomputable def c4290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f433f1fcfc430fdcc0c7f031000c0f030fc03000f1
noncomputable def c4290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3cf0fefc3f803cf3fccbff323c0cbf03203cc8303e
noncomputable def c4290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c4290tl c4290tr
noncomputable def c4290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4290t⟩
theorem c4290tl_closed : every (GhostNGram.checkLocal c4290M c4290S 2) c4290tl.values = true := by
  decide +kernel
theorem c4290tr_closed : every (GhostNGram.checkLocal c4290M c4290S 2) c4290tr.values = true := by
  decide +kernel
theorem c4290t_closed : every (GhostNGram.checkLocal c4290M c4290S 2) c4290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c4290tl c4290tr (by decide +kernel) c4290tl_closed c4290tr_closed
noncomputable def c4290 : VerifiedNonhalting4 := ⟨c4290M,
  GhostNGram.check_neverHalts c4290M c4290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4290t_closed)⟩
noncomputable def c4291M : Machine 4 := unpackMachine4 10277277337
noncomputable def c4291t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe00f3c0f320cfc430fd0c0f8f00cfc030000c000c0f0300c03000f1
noncomputable def c4291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4291t⟩
theorem c4291t_closed : every (GhostNGram.checkLocal c4291M c4291S 2) c4291t.values = true := by
  decide +kernel
noncomputable def c4291 : VerifiedNonhalting4 := ⟨c4291M,
  GhostNGram.check_neverHalts c4291M c4291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4291t_closed)⟩
noncomputable def c4292M : Machine 4 := unpackMachine4 10277277397
noncomputable def c4292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f00f3c0f320c0f8f0fe003c433f1000c0f030fc03030fd
noncomputable def c4292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4292t⟩
theorem c4292t_closed : every (GhostNGram.checkLocal c4292M c4292S 2) c4292t.values = true := by
  decide +kernel
noncomputable def c4292 : VerifiedNonhalting4 := ⟨c4292M,
  GhostNGram.check_neverHalts c4292M c4292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4292t_closed)⟩
noncomputable def c4293M : Machine 4 := unpackMachine4 10277277437
noncomputable def c4293tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x236490000d7346495c0000243078d90000090c2572400035cd0014b000003000000000000c0095c9000003008d92400000c0172570000090c
noncomputable def c4293tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2572617615dd095c90cd857748d92433615dd095cf761761408d93c00cd850095cf361761408d93cd85d8502364f76176140
noncomputable def c4293tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164716294136128) c4293tlll c4293tllr
noncomputable def c4293tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6495cd85d261078d9003349845c95cd85d26117257003349840074c00cd85e001d3361761780074dd85d85e1925700334984
noncomputable def c4293tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14000374b592570000cd251e3640003349400000000c5015c95dd85d26119257761749841e365d85d261172570000cd25
noncomputable def c4293tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132874310732164) c4293tlrl c4293tlrr
noncomputable def c4293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622639359481716) c4293tll c4293tlr
noncomputable def c4293trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x7361763690001c33617534000785d85d4d0001c00dd8d45925785d85d3d6495c336174f478d90cd85d3d5c95e176174f478d985d85d3d
noncomputable def c4293trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6495e17503c9878d90cd40f265c95e17503c9972570cd40f260000037541c08000085d687020001400002c3992570cd40f26
noncomputable def c4293trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32046015337) c4293trll c4293trlr
noncomputable def c4293trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d85d687c00000037541700000d85d687c00070cd7938e0078c000365d801e30cd859760078e176165d8000785d7938e
noncomputable def c4293trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x78dd85d799c01e300335e670078cd85d799c95c97617505f8d92400cd417c95c93617505f8d924d85d417e36497617505f
noncomputable def c4293trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164690524328031) c4293trrl c4293trrr
noncomputable def c4293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132875648503590) c4293trl c4293trr
noncomputable def c4293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407193179938109) c4293tl c4293tr
noncomputable def c4293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x85d84336176174d85d0037400cd0000c0000), (unpackWindows 9 3 6 0x1e31e36592575c95e3649257240007000140000), c4293t⟩
theorem c4293tlll_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tlll.values = true := by
  decide +kernel
theorem c4293tllr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tllr.values = true := by
  decide +kernel
theorem c4293tll_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164716294136128) c4293tlll c4293tllr (by decide +kernel) c4293tlll_closed c4293tllr_closed
theorem c4293tlrl_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tlrl.values = true := by
  decide +kernel
theorem c4293tlrr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tlrr.values = true := by
  decide +kernel
theorem c4293tlr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132874310732164) c4293tlrl c4293tlrr (by decide +kernel) c4293tlrl_closed c4293tlrr_closed
theorem c4293tl_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622639359481716) c4293tll c4293tlr (by decide +kernel) c4293tll_closed c4293tlr_closed
theorem c4293trll_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293trll.values = true := by
  decide +kernel
theorem c4293trlr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293trlr.values = true := by
  decide +kernel
theorem c4293trl_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32046015337) c4293trll c4293trlr (by decide +kernel) c4293trll_closed c4293trlr_closed
theorem c4293trrl_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293trrl.values = true := by
  decide +kernel
theorem c4293trrr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293trrr.values = true := by
  decide +kernel
theorem c4293trr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164690524328031) c4293trrl c4293trrr (by decide +kernel) c4293trrl_closed c4293trrr_closed
theorem c4293tr_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132875648503590) c4293trl c4293trr (by decide +kernel) c4293trl_closed c4293trr_closed
theorem c4293t_closed : every (GhostNGram.checkLocal c4293M c4293S 2) c4293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407193179938109) c4293tl c4293tr (by decide +kernel) c4293tl_closed c4293tr_closed
noncomputable def c4293 : VerifiedNonhalting4 := ⟨c4293M,
  GhostNGram.check_neverHalts c4293M c4293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4293t_closed)⟩
noncomputable def c4294M : Machine 4 := unpackMachine4 10277277457
noncomputable def c4294t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f803cffc0c80f320c0f800f10cfc7f03c000c0f030fc0c430fd
noncomputable def c4294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4294t⟩
theorem c4294t_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294t.values = true := by
  decide +kernel
noncomputable def c4294 : VerifiedNonhalting4 := ⟨c4294M,
  GhostNGram.check_neverHalts c4294M c4294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4294t_closed)⟩
noncomputable def c4295M : Machine 4 := unpackMachine4 10277277477
noncomputable def c4295t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f803cffc0c80f320c0f800f10cfc7f03c000c0f030fc0c430fd
noncomputable def c4295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4295t⟩
theorem c4295t_closed : every (GhostNGram.checkLocal c4295M c4295S 2) c4295t.values = true := by
  decide +kernel
noncomputable def c4295 : VerifiedNonhalting4 := ⟨c4295M,
  GhostNGram.check_neverHalts c4295M c4295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4295t_closed)⟩
noncomputable def c4296M : Machine 4 := unpackMachine4 10277277537
noncomputable def c4296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffcffff00ffc3cff3f3fc0fff0f0fcfc3f00ff0000c0f030fc0f033fc
noncomputable def c4296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff803cf0cff8f3fe0fff80f320c0f83ff10cfc40ff10c3f4f0fe
noncomputable def c4296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4296tl c4296tr
noncomputable def c4296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4296t⟩
theorem c4296tl_closed : every (GhostNGram.checkLocal c4296M c4296S 2) c4296tl.values = true := by
  decide +kernel
theorem c4296tr_closed : every (GhostNGram.checkLocal c4296M c4296S 2) c4296tr.values = true := by
  decide +kernel
theorem c4296t_closed : every (GhostNGram.checkLocal c4296M c4296S 2) c4296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4296tl c4296tr (by decide +kernel) c4296tl_closed c4296tr_closed
noncomputable def c4296 : VerifiedNonhalting4 := ⟨c4296M,
  GhostNGram.check_neverHalts c4296M c4296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4296t_closed)⟩
noncomputable def c4297M : Machine 4 := unpackMachine4 10277277577
noncomputable def c4297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0f320c0f8f0fe003c433f1000c0f030fc0f030fd
noncomputable def c4297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4297t⟩
theorem c4297t_closed : every (GhostNGram.checkLocal c4297M c4297S 2) c4297t.values = true := by
  decide +kernel
noncomputable def c4297 : VerifiedNonhalting4 := ⟨c4297M,
  GhostNGram.check_neverHalts c4297M c4297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4297t_closed)⟩
noncomputable def c4298M : Machine 4 := unpackMachine4 10277277597
noncomputable def c4298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff10c3f400f1fcff3fffc0cfc4fff0fc0f0f0f0000c0f0303cfc3f0fc
noncomputable def c4298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3fff8f0cf3cf3c3f3e3c3f8303e0fff40f320ccf8f3fe
noncomputable def c4298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4298tl c4298tr
noncomputable def c4298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4298t⟩
theorem c4298tl_closed : every (GhostNGram.checkLocal c4298M c4298S 2) c4298tl.values = true := by
  decide +kernel
theorem c4298tr_closed : every (GhostNGram.checkLocal c4298M c4298S 2) c4298tr.values = true := by
  decide +kernel
theorem c4298t_closed : every (GhostNGram.checkLocal c4298M c4298S 2) c4298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4298tl c4298tr (by decide +kernel) c4298tl_closed c4298tr_closed
noncomputable def c4298 : VerifiedNonhalting4 := ⟨c4298M,
  GhostNGram.check_neverHalts c4298M c4298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4298t_closed)⟩
noncomputable def c4299M : Machine 4 := unpackMachine4 10277437257
noncomputable def c4299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cb30fdcc0c8f032f00c400f1000c0f030fc03030fd
noncomputable def c4299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3c3fbf0fe00f3ff3f23fccbff320cfc8303e
noncomputable def c4299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4299tl c4299tr
noncomputable def c4299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4299t⟩
theorem c4299tl_closed : every (GhostNGram.checkLocal c4299M c4299S 2) c4299tl.values = true := by
  decide +kernel
theorem c4299tr_closed : every (GhostNGram.checkLocal c4299M c4299S 2) c4299tr.values = true := by
  decide +kernel
theorem c4299t_closed : every (GhostNGram.checkLocal c4299M c4299S 2) c4299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4299tl c4299tr (by decide +kernel) c4299tl_closed c4299tr_closed
noncomputable def c4299 : VerifiedNonhalting4 := ⟨c4299M,
  GhostNGram.check_neverHalts c4299M c4299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4299t_closed)⟩
noncomputable def c4300M : Machine 4 := unpackMachine4 10277437277
noncomputable def c4300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cbc032cc0c8f032003c430fd000c0f030fc03330fd
noncomputable def c4300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3c3fbf0fe00f3ff3f23fccbff320cfc8303e
noncomputable def c4300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4300tl c4300tr
noncomputable def c4300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4300t⟩
theorem c4300tl_closed : every (GhostNGram.checkLocal c4300M c4300S 2) c4300tl.values = true := by
  decide +kernel
theorem c4300tr_closed : every (GhostNGram.checkLocal c4300M c4300S 2) c4300tr.values = true := by
  decide +kernel
theorem c4300t_closed : every (GhostNGram.checkLocal c4300M c4300S 2) c4300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4300tl c4300tr (by decide +kernel) c4300tl_closed c4300tr_closed
noncomputable def c4300 : VerifiedNonhalting4 := ⟨c4300M,
  GhostNGram.check_neverHalts c4300M c4300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4300t_closed)⟩
noncomputable def c4301M : Machine 4 := unpackMachine4 10277437337
noncomputable def c4301t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe00f3c33f20c3f40f320c0f8f00cfc030000c000c0f0300c03000f1
noncomputable def c4301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4301t⟩
theorem c4301t_closed : every (GhostNGram.checkLocal c4301M c4301S 2) c4301t.values = true := by
  decide +kernel
noncomputable def c4301 : VerifiedNonhalting4 := ⟨c4301M,
  GhostNGram.check_neverHalts c4301M c4301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4301t_closed)⟩
noncomputable def c4302M : Machine 4 := unpackMachine4 10277437397
noncomputable def c4302t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f00f3c33f20c0f8f0fe003c430fd000c0f030fc0300f32
noncomputable def c4302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4302t⟩
theorem c4302t_closed : every (GhostNGram.checkLocal c4302M c4302S 2) c4302t.values = true := by
  decide +kernel
noncomputable def c4302 : VerifiedNonhalting4 := ⟨c4302M,
  GhostNGram.check_neverHalts c4302M c4302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4302t_closed)⟩
noncomputable def c4303M : Machine 4 := unpackMachine4 10277437437
noncomputable def c4303tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x235c90000d5345c9540000243078d70000090c25524000354d0014b000003000000000000c009549000003008d72400000c0152550000090c
noncomputable def c4303tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x25526176155d095490cd855748d724336155d0954f761761408d73c00cd8500954f361761408d73cd85d850235cf76176140
noncomputable def c4303tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164166538322240) c4303tlll c4303tllr
noncomputable def c4303tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5c954d85d261078d70033498454954d85d26115255003349840076400cd85e001d93617617800765d85d85e1725500334984
noncomputable def c4303tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14000374b572550000cd251e35c0003349400000000c50154955d85d26117255761749841e35dd85d261152550000cd25
noncomputable def c4303tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132865720797572) c4303tlrl c4303tlrr
noncomputable def c4303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622089603667316) c4303tll c4303tlr
noncomputable def c4303trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x85d687020001c33617594000785d85d650000037521c09725585d85d3d5c954336174f478d70cd85d3d54956176174f478d785d85d3d
noncomputable def c4303trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cd85d8da878d785d40f260001c00dd8d29525585d40f265495433503c9972550cd40f261e35c33503c99725585d40f26
noncomputable def c4303trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839310) c4303trll c4303trlr
noncomputable def c4303trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d85d687c00000037521700000d85d687c00070cd7998e0078c00035dd801e30cd857760078e17615dd8000785d7998e
noncomputable def c4303trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x78dd85d797c01e300335e5f0078cd85d797c9549761750578d72400cd415c9549361750578d724d85d415e35c976175057
noncomputable def c4303trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164140768514135) c4303trrl c4303trrr
noncomputable def c4303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32046015338) c4303trl c4303trr
noncomputable def c4303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372000217914685) c4303tl c4303tr
noncomputable def c4303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x85d84336176174d85d0037400cd0000c0000), (unpackWindows 9 3 6 0x1e31e35d72555495635c9255240007000140000), c4303t⟩
theorem c4303tlll_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tlll.values = true := by
  decide +kernel
theorem c4303tllr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tllr.values = true := by
  decide +kernel
theorem c4303tll_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164166538322240) c4303tlll c4303tllr (by decide +kernel) c4303tlll_closed c4303tllr_closed
theorem c4303tlrl_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tlrl.values = true := by
  decide +kernel
theorem c4303tlrr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tlrr.values = true := by
  decide +kernel
theorem c4303tlr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132865720797572) c4303tlrl c4303tlrr (by decide +kernel) c4303tlrl_closed c4303tlrr_closed
theorem c4303tl_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622089603667316) c4303tll c4303tlr (by decide +kernel) c4303tll_closed c4303tlr_closed
theorem c4303trll_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303trll.values = true := by
  decide +kernel
theorem c4303trlr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303trlr.values = true := by
  decide +kernel
theorem c4303trl_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839310) c4303trll c4303trlr (by decide +kernel) c4303trll_closed c4303trlr_closed
theorem c4303trrl_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303trrl.values = true := by
  decide +kernel
theorem c4303trrr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303trrr.values = true := by
  decide +kernel
theorem c4303trr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164140768514135) c4303trrl c4303trrr (by decide +kernel) c4303trrl_closed c4303trrr_closed
theorem c4303tr_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32046015338) c4303trl c4303trr (by decide +kernel) c4303trl_closed c4303trr_closed
theorem c4303t_closed : every (GhostNGram.checkLocal c4303M c4303S 2) c4303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372000217914685) c4303tl c4303tr (by decide +kernel) c4303tl_closed c4303tr_closed
noncomputable def c4303 : VerifiedNonhalting4 := ⟨c4303M,
  GhostNGram.check_neverHalts c4303M c4303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4303t_closed)⟩
noncomputable def c4304M : Machine 4 := unpackMachine4 10277437457
noncomputable def c4304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f803cf03cc833f20c0f800f10c3f7f03c000c0f030fc0c7f032
noncomputable def c4304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4304t⟩
theorem c4304t_closed : every (GhostNGram.checkLocal c4304M c4304S 2) c4304t.values = true := by
  decide +kernel
noncomputable def c4304 : VerifiedNonhalting4 := ⟨c4304M,
  GhostNGram.check_neverHalts c4304M c4304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4304t_closed)⟩
noncomputable def c4305M : Machine 4 := unpackMachine4 10277437477
noncomputable def c4305t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe00f3c0f320cfc8303e003c430fd000c0f030fc0f3f032
noncomputable def c4305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4305t⟩
theorem c4305t_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305t.values = true := by
  decide +kernel
noncomputable def c4305 : VerifiedNonhalting4 := ⟨c4305M,
  GhostNGram.check_neverHalts c4305M c4305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4305t_closed)⟩
noncomputable def c4306M : Machine 4 := unpackMachine4 10277437537
noncomputable def c4306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffcffff00ffc3cff3f3fc0fff0f0fcfc3f00ff0000c0f030fc0f033fc
noncomputable def c4306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff803cf0cff8f3fe0fff83ff20c0f80f3203fc430fd0cfc8f0fe
noncomputable def c4306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4306tl c4306tr
noncomputable def c4306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4306t⟩
theorem c4306tl_closed : every (GhostNGram.checkLocal c4306M c4306S 2) c4306tl.values = true := by
  decide +kernel
theorem c4306tr_closed : every (GhostNGram.checkLocal c4306M c4306S 2) c4306tr.values = true := by
  decide +kernel
theorem c4306t_closed : every (GhostNGram.checkLocal c4306M c4306S 2) c4306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4306tl c4306tr (by decide +kernel) c4306tl_closed c4306tr_closed
noncomputable def c4306 : VerifiedNonhalting4 := ⟨c4306M,
  GhostNGram.check_neverHalts c4306M c4306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4306t_closed)⟩
noncomputable def c4307M : Machine 4 := unpackMachine4 10277437577
noncomputable def c4307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c33f20c0f8f0fe003c430fd000c0f030fc0f00f32
noncomputable def c4307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4307t⟩
theorem c4307t_closed : every (GhostNGram.checkLocal c4307M c4307S 2) c4307t.values = true := by
  decide +kernel
noncomputable def c4307 : VerifiedNonhalting4 := ⟨c4307M,
  GhostNGram.check_neverHalts c4307M c4307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4307t_closed)⟩
noncomputable def c4308M : Machine 4 := unpackMachine4 10277437597
noncomputable def c4308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd0fff400f1fcff3fffc0c3f4fff0fc0f0f0f0000c0f0303cfc3f0fc
noncomputable def c4308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3fff8f0cf3cf3c3f3e3c3f8303e0cfc83ff20ccf8f3fe
noncomputable def c4308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4308tl c4308tr
noncomputable def c4308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4308t⟩
theorem c4308tl_closed : every (GhostNGram.checkLocal c4308M c4308S 2) c4308tl.values = true := by
  decide +kernel
theorem c4308tr_closed : every (GhostNGram.checkLocal c4308M c4308S 2) c4308tr.values = true := by
  decide +kernel
theorem c4308t_closed : every (GhostNGram.checkLocal c4308M c4308S 2) c4308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4308tl c4308tr (by decide +kernel) c4308tl_closed c4308tr_closed
noncomputable def c4308 : VerifiedNonhalting4 := ⟨c4308M,
  GhostNGram.check_neverHalts c4308M c4308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4308t_closed)⟩
noncomputable def c4309M : Machine 4 := unpackMachine4 10405597217
noncomputable def c4309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3cf0cc8c3e330f0fd33f40f100c3c30c0f73fd
noncomputable def c4309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4309t⟩
theorem c4309t_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309t.values = true := by
  decide +kernel
noncomputable def c4309 : VerifiedNonhalting4 := ⟨c4309M,
  GhostNGram.check_neverHalts c4309M c4309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4309t_closed)⟩
noncomputable def c4310M : Machine 4 := unpackMachine4 11045597217
noncomputable def c4310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3fc00f100c3c3033c3c3d
noncomputable def c4310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf30cc8c3e0cf83f3
noncomputable def c4310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4310tl c4310tr
noncomputable def c4310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4310t⟩
theorem c4310tl_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tl.values = true := by
  decide +kernel
theorem c4310tr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tr.values = true := by
  decide +kernel
theorem c4310t_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4310tl c4310tr (by decide +kernel) c4310tl_closed c4310tr_closed
noncomputable def c4310 : VerifiedNonhalting4 := ⟨c4310M,
  GhostNGram.check_neverHalts c4310M c4310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4310t_closed)⟩
noncomputable def c4311M : Machine 4 := unpackMachine4 10277917237
noncomputable def c4311tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca056d58003964b356000e590aba0079dc05b6c3cc28f2cdb0f30a3c6da801e7700ab6e60fb2c6ae400010300558f30a1c9356000060000000001805c90000060005580001800001981c601b66e60fb2c
noncomputable def c4311tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6ae401e60ddb6680795ee000001e605ecd58f307ca000b981d6396d58f307ca2ada01e57b8002800058eb36c3cedb440000f3038201563cedb45ab900036a1000a000f2b57268003cad5b6c3cedb45726800058e
noncomputable def c4311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039297) c4311tl c4311tr
noncomputable def c4311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e61981c0018000), (unpackWindows 11 3 5 0x166d96db35726d9ab934ab6d9ab5b5602ac0028000), c4311t⟩
theorem c4311tl_closed : every (GhostNGram.checkLocal c4311M c4311S 2) c4311tl.values = true := by
  decide +kernel
theorem c4311tr_closed : every (GhostNGram.checkLocal c4311M c4311S 2) c4311tr.values = true := by
  decide +kernel
theorem c4311t_closed : every (GhostNGram.checkLocal c4311M c4311S 2) c4311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039297) c4311tl c4311tr (by decide +kernel) c4311tl_closed c4311tr_closed
noncomputable def c4311 : VerifiedNonhalting4 := ⟨c4311M,
  GhostNGram.check_neverHalts c4311M c4311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4311t_closed)⟩
noncomputable def c4312M : Machine 4 := unpackMachine4 10277917277
noncomputable def c4312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4ff0c003c403f1033c0fff0000c0f0303c3c0f00c
noncomputable def c4312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c30fe0f3f803cff0fcbcff20fff7c03203cc8303e
noncomputable def c4312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4312tl c4312tr
noncomputable def c4312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4312t⟩
theorem c4312tl_closed : every (GhostNGram.checkLocal c4312M c4312S 2) c4312tl.values = true := by
  decide +kernel
theorem c4312tr_closed : every (GhostNGram.checkLocal c4312M c4312S 2) c4312tr.values = true := by
  decide +kernel
theorem c4312t_closed : every (GhostNGram.checkLocal c4312M c4312S 2) c4312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4312tl c4312tr (by decide +kernel) c4312tl_closed c4312tr_closed
noncomputable def c4312 : VerifiedNonhalting4 := ⟨c4312M,
  GhostNGram.check_neverHalts c4312M c4312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4312t_closed)⟩
noncomputable def c4313M : Machine 4 := unpackMachine4 10277917337
noncomputable def c4313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0c03c3cf000c3c30fcc3ff0
noncomputable def c4313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3cc3e3cf8cfe33f4ffdff300f10fc4332
noncomputable def c4313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4313tl c4313tr
noncomputable def c4313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4313t⟩
theorem c4313tl_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tl.values = true := by
  decide +kernel
theorem c4313tr_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tr.values = true := by
  decide +kernel
theorem c4313t_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4313tl c4313tr (by decide +kernel) c4313tl_closed c4313tr_closed
noncomputable def c4313 : VerifiedNonhalting4 := ⟨c4313M,
  GhostNGram.check_neverHalts c4313M c4313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4313t_closed)⟩
noncomputable def c4314M : Machine 4 := unpackMachine4 10277917357
noncomputable def c4314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c4314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3e33f8ffe3ff433230f4f3d33f4c3e
noncomputable def c4314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4314tl c4314tr
noncomputable def c4314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4314t⟩
theorem c4314tl_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314tl.values = true := by
  decide +kernel
theorem c4314tr_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314tr.values = true := by
  decide +kernel
theorem c4314t_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4314tl c4314tr (by decide +kernel) c4314tl_closed c4314tr_closed
noncomputable def c4314 : VerifiedNonhalting4 := ⟨c4314M,
  GhostNGram.check_neverHalts c4314M c4314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4314t_closed)⟩
noncomputable def c4315M : Machine 4 := unpackMachine4 10277917377
noncomputable def c4315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c4315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff83320fc4cfd3ff4c3e
noncomputable def c4315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4315tl c4315tr
noncomputable def c4315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4315t⟩
theorem c4315tl_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315tl.values = true := by
  decide +kernel
theorem c4315tr_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315tr.values = true := by
  decide +kernel
theorem c4315t_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4315tl c4315tr (by decide +kernel) c4315tl_closed c4315tr_closed
noncomputable def c4315 : VerifiedNonhalting4 := ⟨c4315M,
  GhostNGram.check_neverHalts c4315M c4315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4315t_closed)⟩
noncomputable def c4316M : Machine 4 := unpackMachine4 10277917477
noncomputable def c4316tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x153bbf5732b1cdf77db001523bf57312bcdf77db0ac7201df6c005cdf77db04c737ddf6c12bc8077db001523bba670054eeee99cac52000060000000001800152000060131480001800001771c60131c8077db0
noncomputable def c4316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d623beef94a958efbbe58a623beef962988003ba50000e38ca040028003ba55d62000ee952baeefb8dc4c53bbee372b14eefb8dcac523bee372b1480038dc4aea000e3713148efb8dc4aea3bee3700000003281
noncomputable def c4316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311172999388) c4316tll c4316tlr
noncomputable def c4316trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a677ddfae9758eeecca62a6601dfae8002eeecca68a623bb32997588eecca68a63bbb3299758800048e000a000123a298800048e00003bb8e08a95eefbbe58a63bbeef95758eefbbe50001bbb8e08002ddc748e
noncomputable def c4316trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4aeb7ddd91d314df77647ac537ddd91eb14807764701537ddd8bd31480776474aea01dd91c00000777172a5601debd8a95df77af68a637ddd3b8a95eeeccd68a6201dd3b975880774ee5d637ddd3b80005f77717
noncomputable def c4316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727341518038) c4316trl c4316trr
noncomputable def c4316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787463141) c4316tl c4316tr
noncomputable def c4316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6efb1df77ddc03beeee1ddd771c0018000), (unpackWindows 9 3 5 0x25755d6314c4a95d6294c5202a40028000), c4316t⟩
theorem c4316tll_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tll.values = true := by
  decide +kernel
theorem c4316tlr_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tlr.values = true := by
  decide +kernel
theorem c4316tl_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311172999388) c4316tll c4316tlr (by decide +kernel) c4316tll_closed c4316tlr_closed
theorem c4316trl_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316trl.values = true := by
  decide +kernel
theorem c4316trr_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316trr.values = true := by
  decide +kernel
theorem c4316tr_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727341518038) c4316trl c4316trr (by decide +kernel) c4316trl_closed c4316trr_closed
theorem c4316t_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787463141) c4316tl c4316tr (by decide +kernel) c4316tl_closed c4316tr_closed
noncomputable def c4316 : VerifiedNonhalting4 := ⟨c4316M,
  GhostNGram.check_neverHalts c4316M c4316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4316t_closed)⟩
noncomputable def c4317M : Machine 4 := unpackMachine4 10277917537
noncomputable def c4317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f3f3c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c4317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3cc3e3cf8cfe33f4ffdfff00f10fc4332
noncomputable def c4317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4317tl c4317tr
noncomputable def c4317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4317t⟩
theorem c4317tl_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317tl.values = true := by
  decide +kernel
theorem c4317tr_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317tr.values = true := by
  decide +kernel
theorem c4317t_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4317tl c4317tr (by decide +kernel) c4317tl_closed c4317tr_closed
noncomputable def c4317 : VerifiedNonhalting4 := ⟨c4317M,
  GhostNGram.check_neverHalts c4317M c4317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4317t_closed)⟩
noncomputable def c4318M : Machine 4 := unpackMachine4 10277917557
noncomputable def c4318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c4318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff83320fc4cfd3ff4c3e
noncomputable def c4318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4318tl c4318tr
noncomputable def c4318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4318t⟩
theorem c4318tl_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318tl.values = true := by
  decide +kernel
theorem c4318tr_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318tr.values = true := by
  decide +kernel
theorem c4318t_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4318tl c4318tr (by decide +kernel) c4318tl_closed c4318tr_closed
noncomputable def c4318 : VerifiedNonhalting4 := ⟨c4318M,
  GhostNGram.check_neverHalts c4318M c4318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4318t_closed)⟩
noncomputable def c4319M : Machine 4 := unpackMachine4 10277917577
noncomputable def c4319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c4319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff83320fc4cfd3ff4c3e
noncomputable def c4319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4319tl c4319tr
noncomputable def c4319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4319t⟩
theorem c4319tl_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319tl.values = true := by
  decide +kernel
theorem c4319tr_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319tr.values = true := by
  decide +kernel
theorem c4319t_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4319tl c4319tr (by decide +kernel) c4319tl_closed c4319tr_closed
noncomputable def c4319 : VerifiedNonhalting4 := ⟨c4319M,
  GhostNGram.check_neverHalts c4319M c4319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4319t_closed)⟩
noncomputable def c4320M : Machine 4 := unpackMachine4 10278077217
noncomputable def c4320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83cf3ff433230fbff003c7f3000c3c30f3c0cfd
noncomputable def c4320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4320t⟩
theorem c4320t_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320t.values = true := by
  decide +kernel
noncomputable def c4320 : VerifiedNonhalting4 := ⟨c4320M,
  GhostNGram.check_neverHalts c4320M c4320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4320t_closed)⟩
noncomputable def c4321M : Machine 4 := unpackMachine4 10278237217
noncomputable def c4321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cf0fc833203c8c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4321t⟩
theorem c4321t_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321t.values = true := by
  decide +kernel
noncomputable def c4321 : VerifiedNonhalting4 := ⟨c4321M,
  GhostNGram.check_neverHalts c4321M c4321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4321t_closed)⟩
noncomputable def c4322M : Machine 4 := unpackMachine4 10662397217
noncomputable def c4322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3cf30f8ffd0cc8f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4322t⟩
theorem c4322t_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322t.values = true := by
  decide +kernel
noncomputable def c4322 : VerifiedNonhalting4 := ⟨c4322M,
  GhostNGram.check_neverHalts c4322M c4322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4322t_closed)⟩
noncomputable def c4323M : Machine 4 := unpackMachine4 11110397217
noncomputable def c4323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30f3cc3e3ff43323cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4323t⟩
theorem c4323t_closed : every (GhostNGram.checkLocal c4323M c4323S 1) c4323t.values = true := by
  decide +kernel
noncomputable def c4323 : VerifiedNonhalting4 := ⟨c4323M,
  GhostNGram.check_neverHalts c4323M c4323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4323t_closed)⟩
noncomputable def c4324M : Machine 4 := unpackMachine4 11430397217
noncomputable def c4324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf03cc3f330f83320fc8f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4324t⟩
theorem c4324t_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324t.values = true := by
  decide +kernel
noncomputable def c4324 : VerifiedNonhalting4 := ⟨c4324M,
  GhostNGram.check_neverHalts c4324M c4324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4324t_closed)⟩
noncomputable def c4325M : Machine 4 := unpackMachine4 11619357277
noncomputable def c4325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cc3c333c3f00033300cc3c0c003f0000c03030cc0c303f0
noncomputable def c4325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f7fff1003f700fdc3fc7cff1003c700f103fc4fff1
noncomputable def c4325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c4325tll c4325tlr
noncomputable def c4325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0f33fefcff80f03f00f8303ecc3f4003ec00f833fe
noncomputable def c4325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3ff3c300f3f03cfc0f0fc3c33fc0fff0300f0cf3c3
noncomputable def c4325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249603) c4325trl c4325trr
noncomputable def c4325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4325tl c4325tr
noncomputable def c4325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4325t⟩
theorem c4325tll_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325tll.values = true := by
  decide +kernel
theorem c4325tlr_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325tlr.values = true := by
  decide +kernel
theorem c4325tl_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c4325tll c4325tlr (by decide +kernel) c4325tll_closed c4325tlr_closed
theorem c4325trl_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325trl.values = true := by
  decide +kernel
theorem c4325trr_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325trr.values = true := by
  decide +kernel
theorem c4325tr_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249603) c4325trl c4325trr (by decide +kernel) c4325trl_closed c4325trr_closed
theorem c4325t_closed : every (GhostNGram.checkLocal c4325M c4325S 2) c4325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4325tl c4325tr (by decide +kernel) c4325tl_closed c4325tr_closed
noncomputable def c4325 : VerifiedNonhalting4 := ⟨c4325M,
  GhostNGram.check_neverHalts c4325M c4325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4325t_closed)⟩
noncomputable def c4326M : Machine 4 := unpackMachine4 11619357357
noncomputable def c4326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f1f033f0cf333cf00fc3f3000c3c3003c3ff0
noncomputable def c4326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfe3ff83033ff4c3e30f4f3d33f4f3e
noncomputable def c4326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4326tl c4326tr
noncomputable def c4326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4326t⟩
theorem c4326tl_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tl.values = true := by
  decide +kernel
theorem c4326tr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tr.values = true := by
  decide +kernel
theorem c4326t_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4326tl c4326tr (by decide +kernel) c4326tl_closed c4326tr_closed
noncomputable def c4326 : VerifiedNonhalting4 := ⟨c4326M,
  GhostNGram.check_neverHalts c4326M c4326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4326t_closed)⟩
noncomputable def c4327M : Machine 4 := unpackMachine4 11619357377
noncomputable def c4327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3003c03f0
noncomputable def c4327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe0c0cc3e0fc4cfd3ff4f3e
noncomputable def c4327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4327tl c4327tr
noncomputable def c4327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4327t⟩
theorem c4327tl_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tl.values = true := by
  decide +kernel
theorem c4327tr_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tr.values = true := by
  decide +kernel
theorem c4327t_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4327tl c4327tr (by decide +kernel) c4327tl_closed c4327tr_closed
noncomputable def c4327 : VerifiedNonhalting4 := ⟨c4327M,
  GhostNGram.check_neverHalts c4327M c4327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4327t_closed)⟩
noncomputable def c4328M : Machine 4 := unpackMachine4 11619357457
noncomputable def c4328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f7fc3d3f3f000f103fc4f33000fc00c30000c0f0303f0c0f0fc
noncomputable def c4328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33c03cf0303c330f3c33c33fe0000c303e0c3f43cfd0f0f80f03
noncomputable def c4328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c4328tl c4328tr
noncomputable def c4328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c4328t⟩
theorem c4328tl_closed : every (GhostNGram.checkLocal c4328M c4328S 2) c4328tl.values = true := by
  decide +kernel
theorem c4328tr_closed : every (GhostNGram.checkLocal c4328M c4328S 2) c4328tr.values = true := by
  decide +kernel
theorem c4328t_closed : every (GhostNGram.checkLocal c4328M c4328S 2) c4328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c4328tl c4328tr (by decide +kernel) c4328tl_closed c4328tr_closed
noncomputable def c4328 : VerifiedNonhalting4 := ⟨c4328M,
  GhostNGram.check_neverHalts c4328M c4328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4328t_closed)⟩
noncomputable def c4329M : Machine 4 := unpackMachine4 11619357477
noncomputable def c4329tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x346f1bb0000d2bc6ec00030071bb04bd3154aea12f4c952ba8000cabc6ec12f4aaf1ba84bd31bc6ea12f480001800000000060005480001804bd201c6ea12f4caf1ba8
noncomputable def c4329tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55378ddf112f4aa577c44bd238ddf101548e377c44bd378ddf10154c5577c44bd3255df1015480037c4000d254aec12f480037c44bd3155df10154c9577c4
noncomputable def c4329tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 877996976) c4329tlll c4329tllr
noncomputable def c4329tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e9780038a5aa5e000e2940002a57a99000038dea640005e37a99000a000e2952f4aa4abc80552a92af212f4de2abc84bd238aaf201548e2abc8055378aaf200000003281
noncomputable def c4329tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa5ea95e294002800048e7a5f78de296a97de378a57a5ea95e29400ac9578a57a5e38de295e97c9578a5aa5f155e29400ac5578a5aa5f255e296a978e378a5
noncomputable def c4329tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102324983973) c4329tlrl c4329tlrr
noncomputable def c4329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91446671300) c4329tll c4329tlr
noncomputable def c4329trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a97aaf14de002aabc537800a80714de7a5e01c537aa9780714de7a5eabc537aa97de2a4de7a5ea92937aa978e2a4deaa5e0001239e978e2a4de7a5f78a937aa97aa4a4de
noncomputable def c4329trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b25493780000e2c303002b1549379e97c9524deaa5f254937800acaf14de7a5f1549379e97caf14deaa5f1bc537800ac6f14deaa5f2bc537aa97c5524de
noncomputable def c4329trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102326662366) c4329trll c4329trlr
noncomputable def c4329trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4807153f055201c54fea97aa4a927002b78aa49de97aa4a927002aa92a49c00a8e2a9277a5f78aa49de978e2a9270000a930c0c0000071617aa5e38aa49ea97de2a927
noncomputable def c4329trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1154995c00049526574bd325494fc154c95253f0000abc595c154caf153f4bd315494fc154c6f153f0552abc54fd2f4c6f153f4bd32bc54fc154c55253f
noncomputable def c4329trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302628078911) c4329trrl c4329trrr
noncomputable def c4329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98747139) c4329trl c4329trr
noncomputable def c4329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252274830) c4329tl c4329tr
noncomputable def c4329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x54af78dc71bc9578aaf254a2a94af18de2abc4038aa4abc5438a80018000), (unpackWindows 7 3 5 0x56a97bd2f055297a40028000), c4329t⟩
theorem c4329tlll_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tlll.values = true := by
  decide +kernel
theorem c4329tllr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tllr.values = true := by
  decide +kernel
theorem c4329tll_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 877996976) c4329tlll c4329tllr (by decide +kernel) c4329tlll_closed c4329tllr_closed
theorem c4329tlrl_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tlrl.values = true := by
  decide +kernel
theorem c4329tlrr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tlrr.values = true := by
  decide +kernel
theorem c4329tlr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102324983973) c4329tlrl c4329tlrr (by decide +kernel) c4329tlrl_closed c4329tlrr_closed
theorem c4329tl_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91446671300) c4329tll c4329tlr (by decide +kernel) c4329tll_closed c4329tlr_closed
theorem c4329trll_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329trll.values = true := by
  decide +kernel
theorem c4329trlr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329trlr.values = true := by
  decide +kernel
theorem c4329trl_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102326662366) c4329trll c4329trlr (by decide +kernel) c4329trll_closed c4329trlr_closed
theorem c4329trrl_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329trrl.values = true := by
  decide +kernel
theorem c4329trrr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329trrr.values = true := by
  decide +kernel
theorem c4329trr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302628078911) c4329trrl c4329trrr (by decide +kernel) c4329trrl_closed c4329trrr_closed
theorem c4329tr_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98747139) c4329trl c4329trr (by decide +kernel) c4329trl_closed c4329trr_closed
theorem c4329t_closed : every (GhostNGram.checkLocal c4329M c4329S 2) c4329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252274830) c4329tl c4329tr (by decide +kernel) c4329tl_closed c4329tr_closed
noncomputable def c4329 : VerifiedNonhalting4 := ⟨c4329M,
  GhostNGram.check_neverHalts c4329M c4329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4329t_closed)⟩
noncomputable def c4330M : Machine 4 := unpackMachine4 11619357577
noncomputable def c4330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff830330f83f133f4cfefff3c3cf3f00f000c3c300fc00f1
noncomputable def c4330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4330t⟩
theorem c4330t_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330t.values = true := by
  decide +kernel
noncomputable def c4330 : VerifiedNonhalting4 := ⟨c4330M,
  GhostNGram.check_neverHalts c4330M c4330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4330t_closed)⟩
noncomputable def c4331M : Machine 4 := unpackMachine4 11683357337
noncomputable def c4331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfe3ff83033ff4c3e03c43f133f4f3e
noncomputable def c4331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4331tl c4331tr
noncomputable def c4331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4331t⟩
theorem c4331tl_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331tl.values = true := by
  decide +kernel
theorem c4331tr_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331tr.values = true := by
  decide +kernel
theorem c4331t_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4331tl c4331tr (by decide +kernel) c4331tl_closed c4331tr_closed
noncomputable def c4331 : VerifiedNonhalting4 := ⟨c4331M,
  GhostNGram.check_neverHalts c4331M c4331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4331t_closed)⟩
noncomputable def c4332M : Machine 4 := unpackMachine4 11683357357
noncomputable def c4332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffe0c0c0cf30f8f3e3cf4cfd3ff4cfe
noncomputable def c4332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4332tl c4332tr
noncomputable def c4332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4332t⟩
theorem c4332tl_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332tl.values = true := by
  decide +kernel
theorem c4332tr_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332tr.values = true := by
  decide +kernel
theorem c4332t_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4332tl c4332tr (by decide +kernel) c4332tl_closed c4332tr_closed
noncomputable def c4332 : VerifiedNonhalting4 := ⟨c4332M,
  GhostNGram.check_neverHalts c4332M c4332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4332t_closed)⟩
noncomputable def c4333M : Machine 4 := unpackMachine4 11683357377
noncomputable def c4333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff33ff000c3c30f3c3c0c
noncomputable def c4333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0c0cf3e33f4ffd30f8cfe
noncomputable def c4333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4333tl c4333tr
noncomputable def c4333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4333t⟩
theorem c4333tl_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333tl.values = true := by
  decide +kernel
theorem c4333tr_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333tr.values = true := by
  decide +kernel
theorem c4333t_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4333tl c4333tr (by decide +kernel) c4333tl_closed c4333tr_closed
noncomputable def c4333 : VerifiedNonhalting4 := ⟨c4333M,
  GhostNGram.check_neverHalts c4333M c4333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4333t_closed)⟩
noncomputable def c4334M : Machine 4 := unpackMachine4 11683357537
noncomputable def c4334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0c0cc3e03c43f133f4cfe
noncomputable def c4334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4334tl c4334tr
noncomputable def c4334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4334t⟩
theorem c4334tl_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tl.values = true := by
  decide +kernel
theorem c4334tr_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tr.values = true := by
  decide +kernel
theorem c4334t_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4334tl c4334tr (by decide +kernel) c4334tl_closed c4334tr_closed
noncomputable def c4334 : VerifiedNonhalting4 := ⟨c4334M,
  GhostNGram.check_neverHalts c4334M c4334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4334t_closed)⟩
noncomputable def c4335M : Machine 4 := unpackMachine4 11683357557
noncomputable def c4335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3cf33f8ffd30f8ffe0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c4335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4335t⟩
theorem c4335t_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335t.values = true := by
  decide +kernel
noncomputable def c4335 : VerifiedNonhalting4 := ⟨c4335M,
  GhostNGram.check_neverHalts c4335M c4335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4335t_closed)⟩
noncomputable def c4336M : Machine 4 := unpackMachine4 11683357577
noncomputable def c4336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3ccfe33f4c3e3ffbffc03c7c3c00c3c30f3f03f1
noncomputable def c4336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4336t⟩
theorem c4336t_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336t.values = true := by
  decide +kernel
noncomputable def c4336 : VerifiedNonhalting4 := ⟨c4336M,
  GhostNGram.check_neverHalts c4336M c4336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4336t_closed)⟩
noncomputable def c4337M : Machine 4 := unpackMachine4 11747997217
noncomputable def c4337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c30330f8003003c00203080f100c3c3033f43c2
noncomputable def c4337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4337t⟩
theorem c4337t_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337t.values = true := by
  decide +kernel
noncomputable def c4337 : VerifiedNonhalting4 := ⟨c4337M,
  GhostNGram.check_neverHalts c4337M c4337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4337t_closed)⟩
noncomputable def c4338M : Machine 4 := unpackMachine4 11748317217
noncomputable def c4338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83030f08ffd0308c3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4338t⟩
theorem c4338t_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338t.values = true := by
  decide +kernel
noncomputable def c4338 : VerifiedNonhalting4 := ⟨c4338M,
  GhostNGram.check_neverHalts c4338M c4338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4338t_closed)⟩
noncomputable def c4339M : Machine 4 := unpackMachine4 11748637217
noncomputable def c4339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf3e0c0c3c20c080c230f8ffd03c4cfdf3c0030f0c3f30ffc0002
noncomputable def c4339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4339t⟩
theorem c4339t_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339t.values = true := by
  decide +kernel
noncomputable def c4339 : VerifiedNonhalting4 := ⟨c4339M,
  GhostNGram.check_neverHalts c4339M c4339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4339t_closed)⟩
noncomputable def c4340M : Machine 4 := unpackMachine4 11748797217
noncomputable def c4340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f08c3e0c0ccfd00c3c3003c40c2
noncomputable def c4340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4340t⟩
theorem c4340t_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340t.values = true := by
  decide +kernel
noncomputable def c4340 : VerifiedNonhalting4 := ⟨c4340M,
  GhostNGram.check_neverHalts c4340M c4340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4340t_closed)⟩
noncomputable def c4341M : Machine 4 := unpackMachine4 11749277217
noncomputable def c4341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fc8c3e0c0ccfd3ff40f100c3c3030f40f2
noncomputable def c4341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4341t⟩
theorem c4341t_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341t.values = true := by
  decide +kernel
noncomputable def c4341 : VerifiedNonhalting4 := ⟨c4341M,
  GhostNGram.check_neverHalts c4341M c4341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4341t_closed)⟩
noncomputable def c4342M : Machine 4 := unpackMachine4 11750237217
noncomputable def c4342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc8c3e0c0ccfd00c3c3003c40f2
noncomputable def c4342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4342t⟩
theorem c4342t_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342t.values = true := by
  decide +kernel
noncomputable def c4342 : VerifiedNonhalting4 := ⟨c4342M,
  GhostNGram.check_neverHalts c4342M c4342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4342t_closed)⟩
noncomputable def c4343M : Machine 4 := unpackMachine4 11939357217
noncomputable def c4343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cf3ff4c3e3cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4343t⟩
theorem c4343t_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343t.values = true := by
  decide +kernel
noncomputable def c4343 : VerifiedNonhalting4 := ⟨c4343M,
  GhostNGram.check_neverHalts c4343M c4343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4343t_closed)⟩
noncomputable def c4344M : Machine 4 := unpackMachine4 12005117217
noncomputable def c4344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83033cc8ffd30c8c3e03c7ff000c7f3000c3c30f3c0cfd
noncomputable def c4344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4344t⟩
theorem c4344t_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344t.values = true := by
  decide +kernel
noncomputable def c4344 : VerifiedNonhalting4 := ⟨c4344M,
  GhostNGram.check_neverHalts c4344M c4344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4344t_closed)⟩
noncomputable def c4345M : Machine 4 := unpackMachine4 12067517217
noncomputable def c4345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3cf30f8ffd0008f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4345t⟩
theorem c4345t_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345t.values = true := by
  decide +kernel
noncomputable def c4345 : VerifiedNonhalting4 := ⟨c4345M,
  GhostNGram.check_neverHalts c4345M c4345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4345t_closed)⟩
noncomputable def c4346M : Machine 4 := unpackMachine4 12068317217
noncomputable def c4346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3cc3e3ff40023cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4346t⟩
theorem c4346t_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346t.values = true := by
  decide +kernel
noncomputable def c4346 : VerifiedNonhalting4 := ⟨c4346M,
  GhostNGram.check_neverHalts c4346M c4346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4346t_closed)⟩
noncomputable def c4347M : Machine 4 := unpackMachine4 12069277217
noncomputable def c4347tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337c8df0bb1cdf2000def4f5cc190bb1cdf30642ec4f5c8df0bb1000e39b2a84003c190aa10000000060005580001800000000ca0400280039ad
noncomputable def c4347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6ef83330af9bb20ccc201eaf83330ab9bbe0ccc201ea01cf2c807ab20ccc200013620e080003208382000a000163ab9bb20ccc2
noncomputable def c4347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055622445005) c4347tll c4347tlr
noncomputable def c4347trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf3064197c003c190657000e37c195cf5cc19065f000001cd85c000320c81fbe6e01bf3080000e6c4030001064100c0003e0c81f
noncomputable def c4347trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6e01be19ef9bbe0c86701ea01be19eb9b806f867be6ec83219c07abe0c867cdf237c197c07ab20c867ae6ec83219eb9bbe0c867
noncomputable def c4347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055637046879) c4347trl c4347trr
noncomputable def c4347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996679670978) c4347tl c4347tr
noncomputable def c4347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x731be106400378e6c7c18c8300018000), (unpackWindows 8 3 5 0xcdf27ae6f9bd73701ea001c0028000), c4347t⟩
theorem c4347tll_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347tll.values = true := by
  decide +kernel
theorem c4347tlr_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347tlr.values = true := by
  decide +kernel
theorem c4347tl_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055622445005) c4347tll c4347tlr (by decide +kernel) c4347tll_closed c4347tlr_closed
theorem c4347trl_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347trl.values = true := by
  decide +kernel
theorem c4347trr_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347trr.values = true := by
  decide +kernel
theorem c4347tr_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055637046879) c4347trl c4347trr (by decide +kernel) c4347trl_closed c4347trr_closed
theorem c4347t_closed : every (GhostNGram.checkLocal c4347M c4347S 2) c4347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996679670978) c4347tl c4347tr (by decide +kernel) c4347tl_closed c4347tr_closed
noncomputable def c4347 : VerifiedNonhalting4 := ⟨c4347M,
  GhostNGram.check_neverHalts c4347M c4347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4347t_closed)⟩
noncomputable def c4348M : Machine 4 := unpackMachine4 12070077217
noncomputable def c4348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3cc3e3ff40323cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4348t⟩
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348t.values = true := by
  decide +kernel
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 12070237217
noncomputable def c4349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83030fc803203c8c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4349t⟩
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 1) c4349t.values = true := by
  decide +kernel
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 12259357277
noncomputable def c4350tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000e295c9700038a50000000ca056b58003744000e38d5d300000e3599d7256000dd100038071ab03b92000dd112e480001800000000060005480001805b9200006012b58003744
noncomputable def c4350tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12b580715bb5ad601c56ecee480715bb00011acce0c0000071617725601c56ed6b7000048e01dc01c5359c97000048e5adc000e294002800048e4adc00012380000e2c383
noncomputable def c4350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1286074284197) c4350tl c4350tr
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 11 3 5 0xb5b92b7392e01dcb5ad2b5b92b3b92001c0028000), c4350t⟩
theorem c4350tl_closed : every (GhostNGram.checkLocal c4350M c4350S 2) c4350tl.values = true := by
  decide +kernel
theorem c4350tr_closed : every (GhostNGram.checkLocal c4350M c4350S 2) c4350tr.values = true := by
  decide +kernel
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 2) c4350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1286074284197) c4350tl c4350tr (by decide +kernel) c4350tl_closed c4350tr_closed
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 12259357457
noncomputable def c4351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3d3ff3ff033f00f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c4351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0c3c3330fccccf3cfbffd30f83fd33f7cfd3ff4033
noncomputable def c4351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4351tl c4351tr
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4351t⟩
theorem c4351tl_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351tl.values = true := by
  decide +kernel
theorem c4351tr_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351tr.values = true := by
  decide +kernel
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4351tl c4351tr (by decide +kernel) c4351tl_closed c4351tr_closed
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 12259357477
noncomputable def c4352tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4bd32cc72a0ef4c552ca83bd31cc72a12f4c731ca83bd32cc72a12f48071ca83bd2acc72a12f480001800000000060005480001803bd201c72a12f4ab31ca8
noncomputable def c4352tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4bd238e5f10ef4e6397c43bd32565f112f4c9597c43bd238e5f112f480037c43bd31565f100038071cb03bd3254b2a12f4c952ca83bd2000df112f4c5597c4
noncomputable def c4352tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302655741096) c4352tlll c4352tllr
noncomputable def c4352tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf98ab360003aa4acd8000e38e5f50003e6397d4000e38ab3612f4aa4acc8000f1565f512f48e2acc83bd2a965f112f4aa597c44bd398ab320003c9597d4
noncomputable def c4352tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77e6398a57a5f98e6295e97c9598a501de38e6295e978e398a5000a000e295e9780038a500011566a740004959a9d000038e6a75e97c5598a5
noncomputable def c4352tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4352tlrl c4352tlrr
noncomputable def c4352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302690240452) c4352tll c4352tlr
noncomputable def c4352trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a5e01c5398077ab314e601dea929399e97aa4a4e601de01c5399e978e2a4e601df98a9399e97800048e7a5ea966294002800048e01de38a9399e97e62a4e6
noncomputable def c4352trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x455638300012558e0c0000e2c3830000acd4e0c00047353837a5f2cc5399e97c5524e601df1cc5399e97c7314e601df2cc5399e97c9524e6
noncomputable def c4352trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102297564390) c4352trll c4352trlr
noncomputable def c4352trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd2acc54fd2f4ab3153f7a5ea92a49cef4807153f4bd201c54fc077e62a9277a5f98aa49c0778e2a927000198aac7c0002a4ab1f7a5e38aa49c077aa4a927
noncomputable def c4352trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef4c95253f4bd325494fcef4c55253f4bd315494fc003c95253f3bd32cc54fd2f4cb3153f3bd31cc54fd2f4c73153f000f2cc54fc003c55253f
noncomputable def c4352trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014175039) c4352trrl c4352trrr
noncomputable def c4352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 464407) c4352trl c4352trr
noncomputable def c4352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32122443941) c4352tl c4352tr
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x54b398e471cc9598ab3254a2a94b318e62acc4038aa4acc5438a80018000), (unpackWindows 7 3 5 0xf4bc077a5e93bd2001c0028000), c4352t⟩
theorem c4352tlll_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tlll.values = true := by
  decide +kernel
theorem c4352tllr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tllr.values = true := by
  decide +kernel
theorem c4352tll_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302655741096) c4352tlll c4352tllr (by decide +kernel) c4352tlll_closed c4352tllr_closed
theorem c4352tlrl_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tlrl.values = true := by
  decide +kernel
theorem c4352tlrr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tlrr.values = true := by
  decide +kernel
theorem c4352tlr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4352tlrl c4352tlrr (by decide +kernel) c4352tlrl_closed c4352tlrr_closed
theorem c4352tl_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302690240452) c4352tll c4352tlr (by decide +kernel) c4352tll_closed c4352tlr_closed
theorem c4352trll_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352trll.values = true := by
  decide +kernel
theorem c4352trlr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352trlr.values = true := by
  decide +kernel
theorem c4352trl_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102297564390) c4352trll c4352trlr (by decide +kernel) c4352trll_closed c4352trlr_closed
theorem c4352trrl_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352trrl.values = true := by
  decide +kernel
theorem c4352trrr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352trrr.values = true := by
  decide +kernel
theorem c4352trr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014175039) c4352trrl c4352trrr (by decide +kernel) c4352trrl_closed c4352trrr_closed
theorem c4352tr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 464407) c4352trl c4352trr (by decide +kernel) c4352trl_closed c4352trr_closed
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32122443941) c4352tl c4352tr (by decide +kernel) c4352tl_closed c4352tr_closed
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 12323357337
noncomputable def c4353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3300f3c303e0cfc430fd3c3f8f00cfc030000c000c0f0300c03000f1
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4353t⟩
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 2) c4353t.values = true := by
  decide +kernel
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 12323357537
noncomputable def c4354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffcffff00ffc3cff3f3fc0fff0f0fcfc3f00ff0000c0f030fc0f033fc
noncomputable def c4354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc03cf3cff83ffe3fff8303e3c3f83ff10cfc40ff10c3f433fe
noncomputable def c4354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4354tl c4354tr
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4354t⟩
theorem c4354tl_closed : every (GhostNGram.checkLocal c4354M c4354S 2) c4354tl.values = true := by
  decide +kernel
theorem c4354tr_closed : every (GhostNGram.checkLocal c4354M c4354S 2) c4354tr.values = true := by
  decide +kernel
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 2) c4354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4354tl c4354tr (by decide +kernel) c4354tl_closed c4354tr_closed
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 12323357577
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c303e3c3f80f33003c433f1000c0f030fc0f030fd
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 2) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
