import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3063M : Machine 4 := unpackMachine4 2229283497
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4464382003201cfdc400000643820001e88c80419e00039f80000000c80407c8003f71000e00373500000fd1c9c3e7839fb7100004fd118000000000600f9e0000180dddc0001630003fa2dcd4
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe6ee000dd3f3cd8073bfb01f33f478deee5800048301f200038dc00c807ee475a52000120c0000e7e8e64a52000120c003fa23a9201eb3f45a380038003a92000e01fa399cb48000483
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883345038) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39f803f00739fa3e88c0018000), (unpackWindows 12 3 5 0x3e799e6c07c8019e6efbbbaee5b9695a5294a40038000), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883345038) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 2549283497
noncomputable def c3064tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x76de0d589d4484e4800008490e492000021244924800008491284e00000b0c0000000000c0076de000003000000158910c0000000e245b1c
noncomputable def c3064tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x443107020076c000389e4001b003562790000000c41c0800000000c4010001e244d6d71b7920035616401b780003562000008910c401
noncomputable def c3064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30064991068) c3064tll c3064tlr
noncomputable def c3064trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1284e0002522f84e2c0000240ce4a100000903492840000240c00070038916e0075d5891343800070000d7120001e24435c4800000d58916e
noncomputable def c3064trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6de7400d5662ce492000252874924800094a1c76de0d5652770076d589178dc001b00389e47792840003395e139200025287
noncomputable def c3064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2040109473335) c3064trl c3064trr
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2022929599758) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x35620038800d55624624430000c0000), (unpackWindows 11 3 6 0x1e4a11db7801db0006db79249248e49284e49284e0001c0000), c3064t⟩
theorem c3064tll_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tll.values = true := by
  decide +kernel
theorem c3064tlr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tlr.values = true := by
  decide +kernel
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30064991068) c3064tll c3064tlr (by decide +kernel) c3064tll_closed c3064tlr_closed
theorem c3064trl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064trl.values = true := by
  decide +kernel
theorem c3064trr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064trr.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2040109473335) c3064trl c3064trr (by decide +kernel) c3064trl_closed c3064trr_closed
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2022929599758) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 2613283497
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef03fc320cc8cf2c0040c100c0cfcf3f0c32
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 3893283497
noncomputable def c3066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0fbf32ccc8f3233cbc32c0c8c32030403033f3cfcc304332
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3066t⟩
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  decide +kernel
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 5237283497
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0ff3cbf3233cbc3ecccb0c10ccbcfc00c0cfc0304f32
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 5301283497
noncomputable def c3068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304032c0c800100c0cfcf3f00c1
noncomputable def c3068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc3ec00ff320ccb3323cc8cf2
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3068t⟩
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tl.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tr.values = true := by
  decide +kernel
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 5365283497
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230c80c100c0cfcf3f30c1
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3ec00ccf2ccc8f32fccbcf2
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 5621283497
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8f032fc0c800c13c007f00100f07c001fc3f033fc0c3f00030003c000fc3c3f03001
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cf3c03ff00ff003cc003f000c300f3c3f8f03efc0f8003e0c3c833f20c0fb0003
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 7861283497
noncomputable def c3071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f33cbc320ccbc3e0307cfcc007c3c00c0c3c33f0c32
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3071t⟩
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  decide +kernel
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 7925283497
noncomputable def c3072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203070c1c0c8cfc00c0c3cf0f3cfc
noncomputable def c3072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc3ef00ff320ccb3323cc8cf2
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3072t⟩
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tl.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tr.values = true := by
  decide +kernel
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 7989283497
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203070c10cc8cfc00c0c3cf0f3cfc
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00fc3efcc8cf2f3c8003
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 8245283497
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f803e30f8cf20f043323fc8ffc03f0cfc30f003003c003c3cf00c1
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03ffc3303cf0ffc0fc033c0fffefcfbcfe300fcc3
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 8309283497
noncomputable def c3075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03f0f8c03003c0c10cc8c3c00c003c33f0cf2
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  decide +kernel
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 8501283497
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004cfcf3f3c3c00c003c30f00fc
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc3e0cc8cf230f8c33
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 8885283497
noncomputable def c3077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbc3e0cc80c10f04cf20ff0f3c33f0c3c00c03f00cf0ffc
noncomputable def c3077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fff3f03fccff3cfc3333ccffef3f83fefff8ff3
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tl.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tr.values = true := by
  decide +kernel
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 8949283497
noncomputable def c3078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbcfe3fc833233cbc3e3ff0f3c33f0c3c00c03300cf00c1
noncomputable def c3078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3078t⟩
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  decide +kernel
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 9013291497
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc13034cc13ff00c10f070f0cfc333000c303003c0cfc
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcffffbc0ffc3c33efcf8ff20cc8cf2f0fbcfe
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 9013355497
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f0c3cbf03200cc8f03e0c0c8300d000c80001000c030fc00304f032
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 10293283497
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200f83c10cc8cf233f0ffc00c00f003f00c1
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff3fbffef0f8f3efcf8c0f
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 11637283497
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0cc8cf200c0cfc0307c3e
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 11957283497
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0cc8cf200c0cfc0307c3e
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 12021283497
noncomputable def c3084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0f833233c800330c80c100cbcfc00c0cfc0007c32
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3084t⟩
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  decide +kernel
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 12085283497
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000ccf2f0f800ff0c803230cbcfc00c0cfc0304332
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 12341283497
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc803e0f0433233c8c013c04cfc00c00f03ff00c1
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f00cc00ffcfbcfefff8c0f
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 12597283497
noncomputable def c3087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff23ff00c100c00f033f03c1
noncomputable def c3087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ff3fbffe00cfc0f
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3087t⟩
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tl.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tr.values = true := by
  decide +kernel
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 12661283497
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f0cc8cf200c0cfc0307c3e
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 12725283497
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03330fbc3e003c33203c8cfc00c00fc0304cf2
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 14133299497
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00cb0c1c034ccdf3f000100c3c3033f00c1
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 14133315497
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd33f3cfc00c0c30f0c00c1
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e00ff03ffcc8cf20ccb3323ccbcf2
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 14133339497
noncomputable def c3092tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde3b2a4f4ed78eca93d6bde3b2a4f4003aa5293500003b2a4740004a5291d000f294a4d400059522017bde00262f00000003201000e00262d000000001803c6a0000601f1a80001806bde00262f00004a52201
noncomputable def c3092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x788003b556bde01d9515ef780765457bdf294a4f4ed7ca5293d6bdf294a4f400380765457bdea94a4f4ed7aa5293d6bdea94a4f5ef7d95293d3b5f654a4f5af7d95293d01daa94a4f4076ca5293d
noncomputable def c3092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31903263037) c3092tll c3092tlr
noncomputable def c3092trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde3b29f28ed78eca7ca6bde3b29f29ef780767aa3b5e01d9ea9af780767aa01da3b29f28003aa52692000e000da48003d95269201da000123800000643820000a910e080004a443827bde0001238003ca52692
noncomputable def c3092trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef88000aa77bde000df680788000aa77bdf2949f28ed7ca527ca6bdf2949f29af780037da7bdea949f28ed7aa527ca6bdea949f29ef7d9527ca3b5f6549f29af7d9527ca01daa949f28076ca527ca
noncomputable def c3092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31903262666) c3092trl c3092trr
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128290528085) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1da5292a52b2a43b280018000), (unpackWindows 8 3 5 0x7be203c5ef7b5ef3b5e03b40038000), c3092t⟩
theorem c3092tll_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092tll.values = true := by
  decide +kernel
theorem c3092tlr_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092tlr.values = true := by
  decide +kernel
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31903263037) c3092tll c3092tlr (by decide +kernel) c3092tll_closed c3092tlr_closed
theorem c3092trl_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092trl.values = true := by
  decide +kernel
theorem c3092trr_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092trr.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31903262666) c3092trl c3092trr (by decide +kernel) c3092trl_closed c3092trr_closed
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128290528085) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 14133379497
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3e30fccf2f3f433230fbc3df0040c133f0030f0c00fcf3f0cfd
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 14133387497
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0ffcfd0cc8cf2f3f00c100c3c3033f0cfd
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 14133395497
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0ffcfd0cc8cf2f3f00c100c3c3033f0cfd
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 14133427497
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c3f43ffc3fff3fffc3c3f3f0fc000c3f0300c3f00ffc
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf03ffc0fc33ff0cff8f3fe00cc830f23c0fbf3fe
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 14133435497
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf2f0f83fff3f40c133f4cfc00c3c30f3f0332
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 15413283497
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33c8c3ef0fbc010304cfc00c00fcf3f0332
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 18101283497
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3f0cc8cf2f0f80c130cbcfc00c0cfcc007c32
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 18165283497
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb03230c80c100c0cfcf3f30c1
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3ef00ccf2ccc8f32fccbcf2
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 18485283497
noncomputable def c3101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00c0c10cc8cfc00c00fcf3f0cf2
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3101t⟩
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  decide +kernel
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 18741283497
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc3e33c8c3ef0cfc010304cfc00c00fcf3f0332
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 19125283497
noncomputable def c3103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc332fff00c10ff003033f3cfc3ff0cf2
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3103t⟩
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  decide +kernel
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 21813355497
noncomputable def c3104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffcffc3efcfbc3f333433200c0cfc0304cf2
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  decide +kernel
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 21813435497
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfd3ff40c100c0cfc3ff03c1
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffffe3fcbc3ef3fbc3f
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 23093283497
noncomputable def c3106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83c10cc8cf20ff0ffc00c03f033f00c1
noncomputable def c3106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  decide +kernel
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 24437283497
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff20ff0ffc00c00fc33f00c1
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 24565283497
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff23ff00c100c03f033f03c1
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3ff3f83fefff8cff
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 24757283497
noncomputable def c3109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8cf23fcbc3e3ff00c100c033033f0332
noncomputable def c3109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ffff83c3f0fccff
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3109t⟩
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  decide +kernel
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 24821283497
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8cf20cc8c32f0c8f320307ffc0c07cfc00c0cfc3ff0032
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ff0f0fcfefffbc3e3fcbff2fcfbc3f
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 24885283497
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf23fc80c100c0cfc3ff0332
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83c3f0ffcff
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 25077283497
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf23fc80c100c0cfc3ff0332
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f3f0ffcff
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 25397283497
noncomputable def c3113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c8ffc00c03f033f00c1
noncomputable def c3113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3fbffe0fcccff
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3113t⟩
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  decide +kernel
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 25461283497
noncomputable def c3114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc80c100c0cfc3ff03c1
noncomputable def c3114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f3f0ffcff
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3114t⟩
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  decide +kernel
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 25525283497
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf20fc8ff23ff00c100c0cfc0ff0332
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3f8ffefff8cff
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 53283537
noncomputable def c3116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfefff8ff20cc8cf2f0f8ffc0304cfc00c03f00ff03c1
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3116t⟩
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  decide +kernel
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 117355557
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3fbffe3fc833233cbc3e0f04ffc03043f000c00f033f03cd
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 181355557
noncomputable def c3118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0fc3e33c8ff2f3f83c10f34ffc00c0cfc0304332
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3118t⟩
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  decide +kernel
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 245355557
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83c10f343320ff0ffc00c00fc33f00c1
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3f8ffefffbc3e0fc8ff230f8cfe
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 437355557
noncomputable def c3120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0ff3e3fcbc3ef3f83cd0cc8ffc00c0cfc0304cf2
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3120t⟩
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  decide +kernel
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 629355557
noncomputable def c3121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303f3fbc3efcfbffe33c83cd0cc8ffc00c0cfc0304ff2
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3121t⟩
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  decide +kernel
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 757355557
noncomputable def c3122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8333f0f8cf23fcbcfe0f34ffc0304ff000c0cf033f0332
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3122t⟩
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  decide +kernel
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 821355557
noncomputable def c3123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd33043c13f04ffc00c00f033f00c1
noncomputable def c3123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcfefff833e33c8ff2f0fbf3e
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3123t⟩
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tl.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tr.values = true := by
  decide +kernel
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 885355557
noncomputable def c3124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83333fcbc3ef3f83cd0cc8ffc00c0cfc0304cf2
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3124t⟩
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  decide +kernel
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 1077355557
noncomputable def c3125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3fbffef0f8cf23fcbf3e0f340c10f04cfc00c00f03ff0332
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3125t⟩
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  decide +kernel
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 1141355557
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0ccff3e3fcbc3ef3f83cd0cc8ffc00c0cfc0304cf2
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 1205355557
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f043cd0cc8ffc00c00fc33f00c1
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcfefff8f3e3fc8c3ef0fbf3e
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 1269355557
noncomputable def c3128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3f3fbc3efcfbffe33c83cd0cc8ffc00c0cfc0304ff2
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3128t⟩
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  decide +kernel
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 117435557
noncomputable def c3129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3fbffe3fc833233cbc3e0f04ffc0304cfc00c00fc0ff03fd
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3129t⟩
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  decide +kernel
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 181435557
noncomputable def c3130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0fc3e33c8ff2f3f80fd0ff4ffc00c0cfc0304332
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3130t⟩
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  decide +kernel
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 245435557
noncomputable def c3131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fefff80fe3fcbc3ef3f83320f043fd3ff00300fc0cfc0304cf2
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3131t⟩
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  decide +kernel
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 437435557
noncomputable def c3132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c3fcf8ff2f0fbcfe0cc80c10ff4cfc00c03303ff0cf2
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3132t⟩
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  decide +kernel
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 565435557
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c33fcbc3ef3f83fd0cc8ffc00c0cfc0304cf2
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 629435557
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c303f3fbc3efcfbffe33c83fd0cc8ffc00c0cfc0304ff2
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 757435557
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f33fcbc3ef3f83fd0cc8ffc00c0cfc0304cf2
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 885435557
noncomputable def c3136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfe3fcbc3ef3f83320f043fd3ff003033f03fc0304cf2
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3136t⟩
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  decide +kernel
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 1077435557
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f0f8cf23fcbcfe0ff40c10f04cfc00c03f03ff0332
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 1141435557
noncomputable def c3138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfc3e33c8ff2f3f83c10ff4ffc00c0cfc0304332
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3138t⟩
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  decide +kernel
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 1205435557
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10ff4ffc00c0cfc0ff00c1
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe0fc8ff2f0fbcfe
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 1269435557
noncomputable def c3140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f33fcbc3ef3f83fd0cc8ffc00c0cfc0304cf2
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3140t⟩
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  decide +kernel
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 53283577
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fefffbc3e33c8ff2f3f80c10f04cfc00c03f03ff0332
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 1525283597
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00c10f04cfc00c03f003f03fc
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0fcfe3fcbc3e03f83fe
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 1589283597
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c3f0f80c3003c0c10cc80fc00c003c33f0cf2
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 1717283597
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0f0ff3e3fcbc3ef3f83323ff00c133f00300cc00fc0ff0cf2
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 1845283597
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3cff3f8ff2f0fbffe0cc8ffc0304cfc00c00fc0ff0cf2
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 1909283597
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c10cc83fc00c00fc33f0ffc
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3030f0fffef0fbf3ef3f8003
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 2229283597
noncomputable def c3147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303cccf00fc03c30f000c3030ccc33f0
noncomputable def c3147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13ff3ffcf3f03fccff00c1
noncomputable def c3147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3147tll c3147tlr
noncomputable def c3147trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cff3ef3fbffef0f833e0cc8cf23fc8f3e
noncomputable def c3147trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03ff0f0fccff3ffccccf
noncomputable def c3147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3147trl c3147trr
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3147t⟩
theorem c3147tll_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tll.values = true := by
  decide +kernel
theorem c3147tlr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tlr.values = true := by
  decide +kernel
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3147tll c3147tlr (by decide +kernel) c3147tll_closed c3147tlr_closed
theorem c3147trl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147trl.values = true := by
  decide +kernel
theorem c3147trr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147trr.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3147trl c3147trr (by decide +kernel) c3147trl_closed c3147trr_closed
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 2357283597
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0fcfc3e33c8ff2f3f83c13ff00c133f00300fc00fc0ff0332
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 2421283597
noncomputable def c3149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83f3f0f8cf23fcbcfe0f04ffc0304cfc00c00fc0ff0332
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  decide +kernel
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 2485283597
noncomputable def c3150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c10cc83fc00c00fc33f0ffc
noncomputable def c3150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0fcfcfe3fcbc3e33f8ffe
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3150t⟩
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tl.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tr.values = true := by
  decide +kernel
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 2613299597
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3203370cd00c80c1c307cfc00c0cfc000400d
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc3e0f3f3cffcc8cf20ccb3323ccbcf2
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 2613307597
noncomputable def c3152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03043c10334cfc00c00f00fc0ffc
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f83fefffbc3e33c8ff200f80fe
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3152t⟩
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  decide +kernel
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 2613315597
noncomputable def c3153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c334032c0c80c1c307cfc00c0cfc00040cd
noncomputable def c3153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c00f0f3f3cf33cbcf2ccc8f32fccbc3e
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3153t⟩
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tl.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tr.values = true := by
  decide +kernel
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 2613331597
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf2f0fbf3e03040cd00c033033f0332
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 2613339597
noncomputable def c3155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf013cff003010cc04f0fc000c000f00c3f033fc
noncomputable def c3155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8c3cd030c8c0cd0030403c10033403cd
noncomputable def c3155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c3155tll c3155tlr
noncomputable def c3155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f8f3f23c0f8f0f203cc83f320c3c833f2
noncomputable def c3155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3ff0fe3f0fbfc3e3c3f803cf
noncomputable def c3155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c3155trl c3155trr
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3155t⟩
theorem c3155tll_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155tll.values = true := by
  decide +kernel
theorem c3155tlr_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155tlr.values = true := by
  decide +kernel
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c3155tll c3155tlr (by decide +kernel) c3155tll_closed c3155tlr_closed
theorem c3155trl_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155trl.values = true := by
  decide +kernel
theorem c3155trr_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155trr.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c3155trl c3155trr (by decide +kernel) c3155trl_closed c3155trr_closed
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 2613347597
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf2f0f80cd00c0cfc0304332
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 2613371597
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0cc8cf2f0f80c100f4c3c00c0c3033f00fd
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 2613395597
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80fdc3f4c32c0040c100c0cfcf3f30c1
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3cbc3e3ccbf3233c8c0f
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 2613411597
noncomputable def c3159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff3fbffe3fc833233cbc3e03f40c10f04cfc00c03f03ff03fd
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  decide +kernel
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 2613419597
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83cff0f8cf23fcbcfe0ff43c103f4ffc00c0cfc0304332
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 3893283597
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ffbffe03f8ff2f0fbcfe0cc80c10f04cfc00c03f03ff0cf2
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 5237283597
noncomputable def c3162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0cc8cf200c0cfc0307c3e
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3162t⟩
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  decide +kernel
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 5301283597
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c80c1c307cfc00c0cfc0004032
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003fcf2fcc8cf2f0f80cf
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 5365283597
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c833203070c100c0cfcf3f0032
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf000c00f33cbcf2f0f80cf
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 5557283597
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0cc8cf200c0cfc0307c3e
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 5621283597
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cb0010307cfc00c0cfc00070c1
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003fcf2fcc8cf2f0f80cf
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 5685283597
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccb0c100cbcfc00c0cfc0307032
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf000c00f33cbcf2f0f80cf
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 5941283597
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc8ffc00c00f033f0c01
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033fffe00fbc3ef3f8033
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 6197283597
noncomputable def c3169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033fffef0fbcfe00cccf20f043323ff003003c0cfc0304ff2
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3169t⟩
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  decide +kernel
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 6261283597
noncomputable def c3170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf0cc8cf200c0cfc0307c3e
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3170t⟩
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  decide +kernel
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 6325283597
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833203c8cf20ff0ffc00c00fc33f00c1
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cf3ffbffef0f8cfef3f8033
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 7733283597
noncomputable def c3172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f3ff3e3fcbc3ef3f80c10cc8cfc00c03303ff0cf2
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3172t⟩
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  decide +kernel
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 9013291597
noncomputable def c3173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf32030c8033203f040f01003040f0d0fff033fc3cff00ff0000c003f00c3f0fffc
noncomputable def c3173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf00f3c0fcf3fff8f3fefcffbfffe3c3f8fff23c0f8f3f20c3c833f20ffcbf0fe
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3173t⟩
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 2) c3173tl.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 2) c3173tr.values = true := by
  decide +kernel
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 2) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 9013299597
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32fc340320c343c1cf04f0d0307ffc0c07cfc00c0cfc3ff30c1
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffffbf3ef3f83cfffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 9013331597
noncomputable def c3175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800c103c340c323cff0fffc000c00c300c3f00f01
noncomputable def c3175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3ff3feffff803cf3c0f8fc3e0c3c8f3f23ffcbf0fe
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0xf0c0), c3175t⟩
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tl.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tr.values = true := by
  decide +kernel
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 9013339597
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323c37f0df03400d303430d0c07ffc0007cfc00c0cfc3ff00c1
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3fbc3efcfbffe3fc8cf2f3c8f32f0c8332fccbff2
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 9013347597
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332003040f0d030c8fffc000c030fc3cff00f01
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcffcffbfffe00f3cf03e0c3c8f3f23ffcbf0fe
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 9013371597
noncomputable def c3178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfcf3f0ff000c0cf0f3c3ff0
noncomputable def c3178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4f3d0c040c10cf7f3d
noncomputable def c3178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3178tll c3178tlr
noncomputable def c3178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff233cbcf23cc8c32f0c8332fccbff2
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3178t⟩
theorem c3178tll_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tll.values = true := by
  decide +kernel
theorem c3178tlr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tlr.values = true := by
  decide +kernel
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3178tll c3178tlr (by decide +kernel) c3178tll_closed c3178tlr_closed
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  decide +kernel
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 9013379597
noncomputable def c3179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf013cff03ffc3fff03cfc000c00cf00c3f033fc
noncomputable def c3179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f200cc80f320fcc80f3d00f0433c10ff040c32
noncomputable def c3179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3179tll c3179tlr
noncomputable def c3179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe03cf8ff3e3c3f8fff20cfc8f3f20ffc8f03e
noncomputable def c3179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c03cf03f3cfffeff3f8f3fefcffbfffe
noncomputable def c3179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c3179trl c3179trr
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3179t⟩
theorem c3179tll_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tll.values = true := by
  decide +kernel
theorem c3179tlr_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tlr.values = true := by
  decide +kernel
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3179tll c3179tlr (by decide +kernel) c3179tll_closed c3179tlr_closed
theorem c3179trl_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179trl.values = true := by
  decide +kernel
theorem c3179trr_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179trr.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c3179trl c3179trr (by decide +kernel) c3179trl_closed c3179trr_closed
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 9013387597
noncomputable def c3180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0cbf3d0cf4f3d00cbffc0c07cfc00c0cfc3ff00c1
noncomputable def c3180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fffefcfbcfe0f3cff2ffc8cf23ccbf32f3cbc3e
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3180t⟩
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  decide +kernel
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 9013411597
noncomputable def c3181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3fc0fff03cfc000c00cf00c3f033fc
noncomputable def c3181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c80f320fcc80c320030403c103cf40332
noncomputable def c3181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c3181tll c3181tlr
noncomputable def c3181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f8ff3e3c3f8fff20cfc8f3f20ffc8f03e
noncomputable def c3181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c03cf03f3cfffeff3f8f3fefcffbfffe
noncomputable def c3181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c3181trl c3181trr
noncomputable def c3181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c3181tl c3181tr
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3181t⟩
theorem c3181tll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tll.values = true := by
  decide +kernel
theorem c3181tlr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlr.values = true := by
  decide +kernel
theorem c3181tl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c3181tll c3181tlr (by decide +kernel) c3181tll_closed c3181tlr_closed
theorem c3181trl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trl.values = true := by
  decide +kernel
theorem c3181trr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trr.values = true := by
  decide +kernel
theorem c3181tr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c3181trl c3181trr (by decide +kernel) c3181trl_closed c3181trr_closed
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c3181tl c3181tr (by decide +kernel) c3181tl_closed c3181tr_closed
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 9013419597
noncomputable def c3182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043010304ffc00c0cfcf3f3ffc
noncomputable def c3182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd3cf7f3d03f7cfd
noncomputable def c3182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3182tll c3182tlr
noncomputable def c3182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff233cbcf23cc8c32f0c8332fccbff2
noncomputable def c3182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3182tl c3182tr
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3182t⟩
theorem c3182tll_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tll.values = true := by
  decide +kernel
theorem c3182tlr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tlr.values = true := by
  decide +kernel
theorem c3182tl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3182tll c3182tlr (by decide +kernel) c3182tll_closed c3182tlr_closed
theorem c3182tr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tr.values = true := by
  decide +kernel
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3182tl c3182tr (by decide +kernel) c3182tl_closed c3182tr_closed
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 10293283597
noncomputable def c3183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f3cff2f0fbcfe030433200c0cfc3ff0cf2
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3183t⟩
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  decide +kernel
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 11637283597
noncomputable def c3184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff8303f0f8cf23fcbcfe0f04ffc03043f000c00f033f0332
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3184t⟩
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  decide +kernel
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 11701283597
noncomputable def c3185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3fcfe3fcbc3efff83c10cc8ffc00c0cfc0304cf2
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3185t⟩
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  decide +kernel
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 11765283597
noncomputable def c3186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f20f0433203c83fc3ff00fc00c03f033f00c1
noncomputable def c3186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cffefff830333fbcfe30fbc3e03f83fe
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3186t⟩
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tl.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tr.values = true := by
  decide +kernel
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 11957283597
noncomputable def c3187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3fcfef0fbf3efff833233c8ffc00c0cfc0304ff2
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3187t⟩
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  decide +kernel
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 12021283597
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc803200040c13ff003033f3cfcfff0c32
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0030c0fcfef0fbf3efff8c0f
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 12085283597
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf23ccbc320ccbf3200cbffc0307cfc00c0cfc3ff0c32
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0030c0fcfef0fbf3efff8c0f
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 12341283597
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233043c13f04ffc00c00f033f00c1
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0ccff3e3fcbc3e0cfbcfe
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 12597283597
noncomputable def c3191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff8333fcf8ff2f0fbcfe0cc80c10f04cfc00c00f03ff0cf2
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3191t⟩
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  decide +kernel
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 12661283597
noncomputable def c3192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330f3fcfef0fbf3efff833233c8ffc00c0cfc0304ff2
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3192t⟩
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  decide +kernel
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 12725283597
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833203c8cf20ff0ffc00c00fc33f00c1
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0ccc3f333fbcfef0f8f3efcf8ffe
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 14133283597
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33cbc3e030403033f0332
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 15413299597
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323337ccd00c80c1c307cfc00c0cfc000700d
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3e0fff3fffcc8cf20ccb3323ccbcf2
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 15413307597
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f340c10f04ccd3fc0cfc00c0cf00fc0ffc
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fffcfe0ffb3fef0f80fe33c8ff2c0fb0fe
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 15413339597
noncomputable def c3197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf334f0df03430dfc340c10037cfc00c0cfc0004c0d
noncomputable def c3197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fbf3e0ffff3233c833230cbc323ccbcf2
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3197t⟩
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tl.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tr.values = true := by
  decide +kernel
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 15413347597
noncomputable def c3198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343c13334ffc00c00f033f00c1
noncomputable def c3198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcfefff833e33c8ff2f0fbf3e
noncomputable def c3198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3198tl c3198tr
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3198t⟩
theorem c3198tl_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198tl.values = true := by
  decide +kernel
theorem c3198tr_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198tr.values = true := by
  decide +kernel
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3198tl c3198tr (by decide +kernel) c3198tl_closed c3198tr_closed
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 15413355597
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343c13f04ccd3ff00c100c00f033f0cc1
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fbffe0cfc33e33c8ff2f0fbf3e
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 15413371597
noncomputable def c3200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1f0f4cfc00c3c30f0f3cfc
noncomputable def c3200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0cc8cf2f0fbcff
noncomputable def c3200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3200tl c3200tr
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3200t⟩
theorem c3200tl_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tl.values = true := by
  decide +kernel
theorem c3200tr_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tr.values = true := by
  decide +kernel
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3200tl c3200tr (by decide +kernel) c3200tl_closed c3200tr_closed
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 15413379597
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc03320c3c8f03e00304f03d000c030fcfc00430fd
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 15413387597
noncomputable def c3202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf2f0f8cfd00c0cfc0304332
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3202t⟩
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  decide +kernel
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 15413395597
noncomputable def c3203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc30f23c0f8f03f0030430fd000c030fcfc0040332
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3203t⟩
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203t.values = true := by
  decide +kernel
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 15413419597
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff3fbffe3fc833233cbc3e0ff43c133f4ffc00c0cfc0304ffd
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 15413427597
noncomputable def c3205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3fefffbc3e33c8ff2f3f8ffd0f04cfd3ff00300fc0cfc0304332
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3205t⟩
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  decide +kernel
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 15413435597
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf2f0f8cfd00c0cfc0304332
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 16885283597
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc83fc00c03f033f0ffc
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0fcfef0f80fe33f83fe
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 17077283597
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c10cc83fc00c033033f0ffc
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfef0fbf3e33f8ffe
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 17141283597
noncomputable def c3209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0c803230c83320c04ffcfff3cfc00c0cfc0ff00c1
noncomputable def c3209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c33ffbffe0ffff3e33fbff2f3c8ff2f0fbcfe
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3209t⟩
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tl.values = true := by
  decide +kernel
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tr.values = true := by
  decide +kernel
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 17205283597
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff83c3f3fbc3e33f8ffe33c80c10cc83fc00c0cfc3ff0ff2
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 17717283597
noncomputable def c3211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c3211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe3fcbc3e33f8ffe
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3211t⟩
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tl.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tr.values = true := by
  decide +kernel
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 17781283597
noncomputable def c3212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff8cf20f043323ff003033f03fc0304ff2
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3212t⟩
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  decide +kernel
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 17845283597
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 18037283597
noncomputable def c3214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc33f303cccf00fc03c30f000c3030ccc33f0
noncomputable def c3214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1fff00c10ff33fc3ff0cc1
noncomputable def c3214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3214tll c3214tlr
noncomputable def c3214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03330fcfefffbc030cf8f3e33c8ff2f0fbf3e
noncomputable def c3214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f0f0cfc3ff0ccff
noncomputable def c3214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c3214trl c3214trr
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3214t⟩
theorem c3214tll_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tll.values = true := by
  decide +kernel
theorem c3214tlr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tlr.values = true := by
  decide +kernel
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3214tll c3214tlr (by decide +kernel) c3214tll_closed c3214tlr_closed
theorem c3214trl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214trl.values = true := by
  decide +kernel
theorem c3214trr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214trr.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c3214trl c3214trr (by decide +kernel) c3214trl_closed c3214trr_closed
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 18101283597
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cb00100c0cfcf3f00c1
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 18165283597
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c833203070c100c0cfcf3f3032
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff00fc3f33cbcf2f0f8cff
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 18357283597
noncomputable def c3217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e030433233c8cfc00c0c3cf0f3cfc
noncomputable def c3217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3217t⟩
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tl.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tr.values = true := by
  decide +kernel
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 18485283597
noncomputable def c3218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f80c10cc8cf2f3f0ffc00c00fc33f3ffc
noncomputable def c3218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3ff3fbffef00ccff
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3218t⟩
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tl.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tr.values = true := by
  decide +kernel
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 18741283597
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f803320c3c8f03efc3f3f001000c030fc3c3f000c1
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 18997283597
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0f833233cbcfc00c0cfc0307c33
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 19125283597
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc3e0cc8cf20fc8ffcfff3cfc00c0cfc0ff00c1
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 20533283597
noncomputable def c3222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e33c8ff2f3f80c10f04cfc00c03f03ff0332
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3222t⟩
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  decide +kernel
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 21813283597
noncomputable def c3223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83ff3fcbc3ef3f83c10cc8ffc00c0cfc0304cf2
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  decide +kernel
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 23157283597
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c10cc83fc00c00fc33f0ffc
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe3fcbc3e33f8ffe
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 23285283597
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c10cc8cf20ff0ffc00c03f033f00c1
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0fcfef0f80fe33f83fe
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 23349283597
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc833233c8ffc00c0cfc0ff00c1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcffef0f8cfef3fbffe
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 23477283597
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2030433233c83fc00c033033f0ffc
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfef0fbf3e33f8ffe
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 23541283597
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc83323cc8c320f04032f0c83013ff3ffcf3f00300fc0cfc0ff00c1
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffffff83fe3ff83c333fbc3efcf8ff2f3c83f2ffcbcfe
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 23605283597
noncomputable def c3229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0f0fcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  decide +kernel
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 23669283597
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc8cf20fc8ffc00c0cfc0ff00c1
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff000c3030f0cffefcf8cfef3fbffe
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 23797283597
noncomputable def c3231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3231t⟩
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  decide +kernel
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 23925283597
noncomputable def c3232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3232t⟩
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  decide +kernel
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 23989283597
noncomputable def c3233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c10cc8cf20ff0ffc00c03f033f00c1
noncomputable def c3233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3233t⟩
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  decide +kernel
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 24117283597
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc83fc00c03f033f0ffc
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe3fcbc3e33f8ffe
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 24181283597
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc8ffc00c0cfc0ff00c1
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe3fcbc3e33f8ffe
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 24245283597
noncomputable def c3236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3236t⟩
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  decide +kernel
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 24309283597
noncomputable def c3237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  decide +kernel
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 24565283597
noncomputable def c3238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0f0fcfef0f80fe0ff8cf20f043323ff00300fc0cfc0304ff2
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3238t⟩
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  decide +kernel
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 24757283597
noncomputable def c3239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3fbc3efcfbffe33c80c10cc8cfc00c03303ff0ff2
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3239t⟩
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  decide +kernel
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
