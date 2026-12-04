import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c163M : Machine 4 := unpackMachine4 11306313217
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff340c10f043cdf3c0ff000c00f033c3ff0
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8fc2ff0803efc08cc2300bc023c0bcc2
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cfc03c30fcccf0f3cfcf30f
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 16426313217
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f50d00001c2500010025760b522df00025718000000003100400006110c4015214800095c6042df000257180000000000c0000005d8443000042c00095c60e2df00025718
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38b7c00001809b48b0095d87d0042c000018094852000006027d484000049c4010b0095d87d0046c02574986139b0095d2616d26c02574986138b0095d87d
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 550997069254217) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10b7c0257518846d200024b5e39b4800092d7926d200024b5e6d22c00007c98010b25761f460001000002c3800045d844b0e84e2c00007c99484e00024b5e
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2df500009357ce6d225761b2f49b4895d86cbcb7d4000721370001095d86cbd484e25761b2f852180000240cb7c6000009030000095d8444c46d225761b2f
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73418170960131) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319816149763586) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x95d80095d7611000240000), (unpackWindows 18 3 6 0x7d48522df38b7c42df6d26e139b0046cb7d45214926d239b4846d252139b48b84e2c010b000100000), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 550997069254217) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73418170960131) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319816149763586) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 17706313217
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000058e00093a3d6380458000302bc1a04ce9773068133a5d836e0000c0800000032010001478c8040458009998000000006000004e8f180836e00266600020133a2d
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5de00025b3e19800096cf000099d1e4d7782674cb7866099d32df30c813385222cc000120c8bb8133852cc1a0002e98045a674bbebc3204ce149b730000483
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3231560240038) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x267402673a3c0048000), (unpackWindows 11 3 5 0x19866f0cc1b722ef0cc1778660dbc1a022c0020000), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3231560240038) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 21546313217
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c008f3c20ff3403cd0cf34300200304f3f03ffc0f0f0000c030f0033c003c1
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc0ff03ccc0f3ff33fc0cfe300cc3f3e000f8303e003fbc033
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65474) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65474) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 22826313217
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aef812db490001888c8040020135c2d22fa04b6d26dfe8009a9800000000600000571118001160026a600000003201
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x800016380458000302b7fa0000c0bb6f8135c7522fb5c6dd67aefd71b759fbbf5c6dd67f6f8135c75
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4324899085129) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbbe04d65888be8135962ebbe04d6589dfb0009fb6edbe0003a9bf6f8000ea65f6c0027ed8045a6b8ec6
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x77ec9ae37fddf900096d75f6c9ae37fc00026b889377dc9ae3fb88b30000483ff4c000120d7d900096d7
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638302191598) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 628168078) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x26b8026b5c440048000), (unpackWindows 13 3 5 0x7edfedbff77faefdbfd22faefd97db3bee5f5c022c0020000), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4324899085129) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638302191598) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 628168078) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 24106313217
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff340c10f043cdf3c0ff000c00f033c3ff0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8fc2ff0803e0308cc2f008f02fc0bcc2
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330ccc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcff0ffc0fc33fc3cf3f300ff33f
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1066329237
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0cc3fdcff4c0233300c100c0cf0c0330c1
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1066329257
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff073c13f070c1c0040c10f04cccf3c0c0cc3c003030c00f033c3ccc
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f803330fbc0200f80fe0008ffdfff43fd03f70fdcff4c02
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1066329277
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ec0cf3fd300803e03070c100c0cf033303fd
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1066329337
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403fd0cf3030cc0f3303fcc00c3033f00ffc030f0000c00c300f3c00f0c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3303ccc33333cccccf3300cc003e030f833020c0083c020fc08cc33
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1066329357
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0200f80c100c0cf0333033d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1066329437
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0200f8ffdf3f43fdfff40c133f3cfcf3c0030f0c0cf0f0f0cfd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1066329457
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff073c13f070c1f0040c10f04cfcf3c3c3cc3c0030f0c00f033c3cfc
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f803330fbc0200f80fec008ffdfff43fd33f7cfdcff4c02
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1066329477
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb033f00bffd300803e0ff7cfc0307cf000c0cf033f0ffd
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1066329537
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff40c13ff3ffc0f04cfcf3f3cf000c0cf00fc03fc
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f3f83fe3ffbc3e03f803e300bc0230f8cfe
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1066329557
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0200f80c100c0cf033f03fd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1066329577
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd03043fd3ff4cfc00c0cf0f3c3cfc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff8ffefff8cfef00803ef0fbcfe
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1066337217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd3f043c1cf07fc10307cf0f0070f000c00f033c30c1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc0fe00f8c3ec3fb0023008ffd0ff73fdfff7c02
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1066345217
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f0fbc0200f8cfefff43fd3ff7cf000c0cf00304c02
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 12586353217
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1678c8040020133aad0000000c8048bcb3bd9e822f3def67a000041e320122f3d6767a08bc813d9e822f296767a000042cf18000000000600000320f180011600266608bca7bd9e8
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bcb3acd4222f3deb35088bc812cd420117d6432f8045b216cbe22f29eb3508002320f58e00090b3d63804580003020116ceceb94045f7b3ae500080001638045a590cbe
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18697894629) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x179d77bdeb35e7404b3b0d79d27bdeb35e749677acd79d759deb35e74cef7acc0027590b2f5e740027acc000259079322f3d6435688b300004830000c859e4d79d013deb3
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x45b3ac8570117deb215c002012c85722eacef593c8baf7bd64f01169eb215c8baa59d64f22ebd67593c04a800964f5e74ceb3b0d79d77acec322ea04f593c8baa7bd64f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1622733934275) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600395287898) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x77bd677a9ef7acea59d027ac85bac82590859ec83fbd633ac4f5804b00048000), (unpackWindows 4 3 5 0x22f2022c0020000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18697894629) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1622733934275) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600395287898) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 25386353217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8c023ff7ffdf0080c10f07cf000c0cf00fc03fd
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0fcccff0ffcffefffbcfe03f8cfe0ffb033
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1066369237
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fc3ff000303f000c0cf0f3c33f0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07fcc0f333cc3f300c1
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef00803e30fbffd0ff73fd3ff4c02
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1066369257
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fd0f07fcc03040fd0f30ff0ffc3cf000c0cf00fc0fcc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb0330ff8cfef3f8ffef0f803e30f8c023ff7ffdf0080fe
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1066369277
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0ffc03f000c0cf0f3c33f0
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f070c13f33fcc03043c1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c02cff4ffdfff7c02
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1066369437
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd0f04cfdfff03fc3ff00c133f03f0f0f0cf000c3c30f3c3cfc
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb0330ff8cfef3f8ffef0f803e30f8c023ff7ffdf0080fe
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1066369457
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03043c1f3f43fc3ff3cf000c0cf00fc3ffc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f3f83fe3ffbc3e03f803e300bc0230f8cfe
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1066369477
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03043c10ff43fc3ff3cf000c0cf00fc3ffc
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cfcfe0ff8ffef0f80fef00803e30f8cfe
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1066369537
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03043c10ff43fc3ff3cf000c0cf00fc3ffc
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cfcfe0ff8ffef0f80fef00803e30f8cfe
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1066369557
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03043c10ff43fc3ff3cf000c0cf00fc3ffc
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cfcfe0ff8ffef0f80fef00803e30f8cfe
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1066369577
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8af60000c08002000058e6c5604cefb40020133bad5c5604cefb404580003020000000c8048b8a677aaccb6299deab004580099980000000060000026777908af600266600004eef201
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22cc000120d7b300004835e5a04ce37b2dca6776d6011604ce379b9681338decb620025739b96cef5cc622e20025738045cef5cc66c56000369800226775be5e5b3bd73188bca6776d6
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319330726) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4cee04cc0048000), (unpackWindows 12 3 5 0x8af796e48bce5b122e2dcb5796b62b5c56022c0020000), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319330726) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1066377217
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ffdfff4c0203043c100c0cf0f3c03fd
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 25386385217
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c23ff7ffd30080c10f07cf000c0cf00fc03fd
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3fffffb0330fcfcfe0ff80fe30fbc3e33f8ffe
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 4906393217
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa3d60002e98002000058e000919b56380458000302a3d604c6776ef581319dd7aee0000c0800201319ad0000000c8040004da320122ee00262600000000180000119b460004580098987aee002626004581319dd
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1777a633a2f251e98ce8bdf47a633a2f000098cda4c8b300004835dcc000120c0022633a2fbbe804c5f3804a01317cea3e804c5f39f4780095c6011698ceed894780095c65dde00257188bb81317ce
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3226996837286) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2633026319b40048000), (unpackWindows 13 3 5 0x3d7722ef77d28fa00945ddefa3c947ddeba3d6022c0020000), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3226996837286) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 6186393217
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1002555cb5848c00025f70000000003100400005cf0c40110b6c0009546112db000255180000000000c0000005573c3000042c0009546202db00025518
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x400000b0e0042c0000180912db0000060280b6c00001809b44b0095576d45848025f80c606120097e0310042c02555db5280b0095576d
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77043133308977) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x95573c4c42c6000009032db180000240d231c000009032db4400092d5842db0095515e6d12c00006c99280b00001b260042c95576cf984a000024b7e
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x128180095525f818480009315c01180095525f6d1600255497c461200024c5700010955760bcb6d12555d82f61280955760bd161200024c57
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427211807005735) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18613521166) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x95570095555cf000240000), (unpackWindows 17 3 6 0x184a080b6d12db10b6d28186d160011881849161211848b6d161231280b6d12c010b000100000), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77043133308977) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427211807005735) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18613521166) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 11306393217
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c10f043fd0fc0ff000c0cf0f3c3ff0
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcc23f0bfc23c0bf02300bc020c08cc2
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfcf00f03cf0f30fcf0cf
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 16426393217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008ffdf3f43fdfff40c10f07cf000c0cf00fc0cfd
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f3fffb0330fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 17706393217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00803e3ff7ffd30080c10f07cf000c0cf00fc03fd
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0cc3f30ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 22826393217
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00803e3ff7ffd30080c10f07cf000c0cf00fc03fd
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0cc3f30ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 24106393217
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c200f8c023ff7ffdf0080c10f07cf000c0cf00fc03fd
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc0ffc0cc3f30ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 25386393217
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00803e3ff7ffd30080c10f07cf000c0cf00fc03fd
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0cc3f30ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8874289217
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20334c023c08f3000c0c300cc00c1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00fcc3f33300f833ec0cf0f3
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 8874313217
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08f020308cc203040cd00c0c303cc0c02
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00f0c3f30fcccf0f30cfb0330ccc00f
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 8874393217
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0803e3c08cc20f080c103f433000c0c303cc0c02
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf0fcf3f3c0cf333c3cf00f
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 15274289217
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x83e570b40024795c2d0000000c8057268e318f05c9b18c63c0000570f2015c9a000e3c0045c63cac8011601f2b6000072b87900000000060176d8000180011638f2b2172680718f0
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22e438f1b5c8b9463c6d722ec000369c045c79596222cc000120c8b9007c6d70009cae16f8002000058e01160026c688bb0003e6d22e438c78d48b94631e3501160000c080458f95962
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599416839733) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118f071e007ce5711e547cac6311c6201c40018000), (unpackWindows 5 3 5 0x117622e4022c0020000), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599416839733) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 15274297217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fccc230080c2c30803e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 15274313217
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0ccf830c23c30bf0c230337c0cd000c33030003043002
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fc33333cccff3333f3fbfcfefccf80cfe0f3f8c033
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 15274377217
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4fc1ff040fdc3043c100c0c3003073c1
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03fb0fec0cc03ef008cc2f308c3e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 15274393217
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0fe000f8f0c2fc30bf03efc00bc0fd0c00800c1000c33030303f430c2
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fcf3f3f00cc33f3fcfccfffeffff80ffe3cffbf3fe0fff8c033
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 21674289217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23fc00c100c033033c03cd
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f30cfb033cccf3f3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 21674313217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330830c23c30830020cf343fcd3c00803c13ffc000c1033c000300c3c0f0f03cfc003cd
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffccfff0ffc0f3f300ffc03ff03ffc033033f8c0330fcf8ffc2000f8303e003f80f33
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 2538241337
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc13330700c1303040cc1c0cc000cc000c3003000cc000c1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3c30f33003c03cf00cfb033e0c308003ec00f8c033
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 3818289217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333040cc1c330430c10030700c1cc304cf3003cc30f30c0cc00030300c0033030cc30001
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c2cc30833c2cc00800020c00830c203f3403cdc0f3400cdcf307000dc03370fcd
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3c03cc30f3300cccf3e000cc00f303cfb033e30cf8c03ecff08003e00cfb0f3e
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf03f3f0fcfc0f3cc0cf00f3cc3cfcffcccff30ffcc0ff3c0fccc3f3c3fccc00f
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x330ccc00), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 8938257217
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1560f1005640d009713800000000031005058a25560f780000000000c00000025560f101162895583de0010d00971380
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x41628000979c5641600970a4d11628000979c5059025c4d63559059560f40a4000425c4d63511640971358d4011600970a4d
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1195435610153) c215tll c215tlr
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x58a78025561bc436000025c5740d800009715ca79b0002551b79b180000240c010d0002551b00010025560dd640d0095606241640955834f8010d0095606200010955834f8a79b000006020001000003439629e00001b2611640955834f8434600000903
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1155346204162) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x25c255600255000240000), (unpackWindows 12 3 6 0x58a78a79b59058011641640459059034010d41628458a000100000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1195435610153) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1155346204162) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 8938265217
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc200f8c023c08cc23cc00c100c0c300cc00cd
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 8938273217
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833e3c08cc23f080c1033433000c0c303cc0c02
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0c3f30fc33cff3003ccf3cccf0f3cfcf00f
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 8938289217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc200f8c023c08cc23cc00c100c0c300cc00cd
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 8938297217
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0803e3308f0203083c20334301030433000c0c303cc0c02
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c30fcc3f0cf003f3f33fcf0f3c0cf33333cf00f
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 8938305217
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0cf8cc20c08f023f080c1033433000c0c303cc0c02
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c3f3cfcf0f3cccc0f333ccff3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 8938313217
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ec0ccfc23c08cc200f80c1033433000c0c303cc0c02
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c3f3cfcf0f3cccc0f333ccff3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 8938385217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0803e3c08cc20f080c103f433000c0c303cc0c02
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f3f33fcf0f3c0cf33333cf00f
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 8938393217
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833e3c08cc23f080c103f433000c0c303cc0c02
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf0fcf3f3cccf0f333ccff3
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 10218241217
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c0203080c100c00010c04002
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf300cf03303cc3f3
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 15338241237
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03ec0cccf303070c100c300c3330c02
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 15338241277
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03ec0cccf3c304c0200c0ccc030403e
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 15338241337
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc08003e0f00800c10c00833020cf3030cc0f330030c000c00c3003c303fcc
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff33fccc3f30cfcc3ff3333ccc0f30c3ccc333300cccc3333ccc3cf3
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 15338241477
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff00f8c02f00bcfc00c0cfc0307c3e
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 15338241537
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8c0203043c1f0083fc3ff0cfc00c03f0f3f3ffc
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffcffefffbcfe03f8cfe0ffb033
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 15338241577
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef00803ef0f80c100c0cfcf3f0c02
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3cc3ff3fff0330ff8ffefff8cf3
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21738241237
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x117d026359645f65a00009b4422fb200131d5462fb200131d54ecb5600000b24000000000018096ad6000001800000002635790ecb56026357b0
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x40000058ed598b000003025f739000003025f65a4c6af6590000000003201000004c6af201ecb56000036590008b00000302
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3713587677976932) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x116600000483d317d00009cc60008b00131ed69698b00131ed6ecb4c026355be22fb900000ca662fb900000ca600004026355be0117d00009cc6
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x62fb900131ae796acc00131aaf22fb900131ae75f7390000989bee726000004830008b0000989bd598b0000989b0000400131aaf
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3150538900243587) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2650699196269966) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x2635001310000900000), (unpackWindows 16 4 5 0xd317d0117d5f65a62fb922fb95f739ecb5662fb222fb2ecb4c96acc9698bd598b0008b0000400000), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 3) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 3) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 3) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3713587677976932) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 3) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 3) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 3) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3150538900243587) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 3) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2650699196269966) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 21738241277
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85ea0002a9800225f35b6bd6a0000c08002000058e5dea0002a9800000032010000f9b48048bba5f38540000000060000025f3690bc2e97ce1500458000302
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x177a812f9d785ea04be75c045800979bbd6a0025e6c002012f9af85e004bef388b30000483bc2e0026af8045812fbce5de004bef3ab530000483
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600087501502) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4be604bc0048000), (unpackWindows 10 3 5 0x2f0b917785eabbd6f5ac2f05de0022c0020000), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600087501502) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 21738241397
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x898d56d88bc8009bc6cdee0000c08002000058e5e6e0002e98000000320100011ab4804002565592c00000000600000263569022f298d65700458000302
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e6e04c6b7c045c6b2ae70116002626f37b800989b000804c6abc00049e94830001593d20c000252948322cc000120ef7300004830000f4a520c0004ab2793
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657516758) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1595531acab28d6404c6b27c9e97a5294a40048000), (unpackWindows 6 3 5 0x8bcaf37cdee022c0020000), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657516758) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 21738241477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e300bc0200fbffc03043fc00c03f03ff03c1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccf3f3cc3ff3ffbffe33fbcfe0ffb033
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21738241497
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e300bc0230fbffc03043fc00c03f03ff03c1
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fff03333ccffef3f83fefffbcf3
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 21738241537
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e300bc0200fbffc03043fc00c03f03ff03c1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccf3f3cc3ff3ffbffe33fbcfe0ffb033
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 21738241577
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83c2300bc0200fbffc03043fc00c03f03ff03c1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3cc0ff0fffffec0cc3fe33fbcfe3ff8cf3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 21738241597
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e300bc0200fbffc03043fc00c03f03ff03c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3cc3f30fffffec0cc3fe33fbcfe3ff8cf3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 746609297
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040cc10cc33300c00c33330c000303330cccc33030000c0303000cc0300c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccccf3003cc0033300ccc0f3000f830c20f308cccd303340ccd0c008033e
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 746617297
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ccccc0000c0c0300330000c03030cc0c03330
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c10330433010cc33330c00c073301
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330830c20330800c203334cccd0c008c0c2
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033ccc033000f8033e000cc00f3
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 746625297
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30400cd0003033f00ffc00c0c0c3c033300fcc00c30000c030300f0c03cf0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f33000cc003e030f80c3303c0803020cc08300200f340fcd0f0083f02
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 746697297
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c030c0c00c0c3000300c1
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00cc03ec3f4c02f008c3e
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
