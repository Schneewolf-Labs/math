import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c130M : Machine 4 := unpackMachine4 15413997297
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cffc3ef0c8c3e00fccf103c70f1333003003330cc30c4ccd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 15414077297
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0c8c3e00fc0f100c00cc30c4cfd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 15414093297
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f333cc30c70cc00c30300330ccc
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f803fc0fcc3e33c4c0df0cbc3e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 15414157297
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03ffc3230f8cfe30c40f100c00cc0f30c0d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 15414237297
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03ffc3230f8cfe30c40f100c00cc0f30c3d
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 15414309297
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c8c3e00fc0f100c00cc30c7c0d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 15414389297
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f7c3d0f30c3100c03f003300f1
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f03fccff33f83fef0c8c3e03f8ffe
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 16692989297
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd0fc00cc00c3c3033c03cc
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff803f03fccfec0f8c3e03f83fe
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 16693021297
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d003300c31003c4f3f0000c0f0303c3c0fff0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f320c0f830320c33433cd0ff343332
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 16693093297
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3230f803f0f300f100c3c300330cfd
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 16693101297
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff33f8c3230f8ffe33f40f10fc40cc00c3c300f303fd
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 16693109297
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3fe30f8cfe3ff8cfd03c43f10330030f0c03f00f30c32
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 16693117297
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe00fc0f133f40cc00c3c300f30c32
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 17205445297
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0303c40300330c32
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 17845445297
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0cc03f03c4c3200c00cc0f30c3e
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 18164485297
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300200fc4c002f000803cc000c000f00033000f1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc3003000f8303e0c3f8f003
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 18166085297
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3a6001ea880029eb95b6000a000163a314000038274d00000e0a7188007aa20000000ca05d399eb9b449da67ae6d10000572b71400000000600000000b71400007ae5ae0000572d281
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x273b00f59e7b4ec03d679e76980078d7001c7ae66bdd3980078d703a603d679e738800089fb4e2000227e7188000403b4e203d731800700f5cce03a6000100c00700009af
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695227202758) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3d7203d40038000), (unpackWindows 10 3 5 0x2d3b4e769da6e9cc0e9da719ce338c40070000), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695227202758) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 18483205297
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00ccfe300c03f00f80f10fc40cc00c00f00f30c3e
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 18675349297
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000123a7388075cae9c56000ea74000000328100015cb4a040e98003a9d74e63ae6d10000572971400003ae5ae1d338000180000000006022b3800018000000025c527698eb9b44
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x273b00759e7b4ec01d679e76980038d7001c3ae669dd3980038d703a601d679e738800058fb4e2000163e7158000383000a3ae52d80070075cce03a60000e0c00700009a7
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107543538862) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d7201d40018000), (unpackWindows 10 3 5 0x2d3b4e769da6e9cc0e9da719ce2003a7158000), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107543538862) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 18740485297
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff0fbc0230f8c3303c7cccf0c70cc00c00cc33330f1
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 18742085297
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fccf0c40f10f333cc00c00ccc330fcc
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc3330f8cfef3fbc33
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 18804485297
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f8c3303c40300333c02
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 18806085297
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c00ccc3333cc
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc3330f8cfef3fbc33
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 19123205297
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf3003ccc0f30c3cc30fc000cc000c003f0c0fc300cc
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc40ff1c3fc4cff1cff3000f1c3f30cfcc0ff3300f1
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cf33fe3cff83033cc3f8f0fe003fb00fe0c3f833fe
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffc30ffcc3fc03ff003ff00ff0c0ff303f3c0fcc0ff
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 23092413297
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc20ff40c230f833103c40cc00c0cf0333033d
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 23860645297
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfc3333cfbf3e00fcc3e0308cc203c40300330ccc33c7c3e
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 23988645297
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe0f08c3e33f80f100c00cc0f300c2
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f33ccff300fc0ff
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 23668965297
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fb003300c0f100c0c0c03300f2
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 24308965297
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf333c0c00c03f030300cc
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fc80f2ff300f10fc4cf2
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c158tll c158tlr
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0fffcf3c0cccf33ff8c3e33f83fefff803f
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 23798245297
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03f30f83f3c0fc3f203c8cf23f300300330ccc03c4ff2
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 24821445297
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fc0c33fc8c3e03c4030033033133c83c3
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 24883525297
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f80c303c40300330302
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 24885125297
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3e3fc4332f0f8cf13f300f1333003003c00cc0f303f1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ff3f0ccc30f0fffef3f8ffe030c03f
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 24885285297
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3e33c8ff2f0f83f13f300f1333003003c00cc0f30332
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ff3f0ccc30f0fffef3f8ffe030c03f
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 25524965297
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33f80f10fc43f233303cc00c03f00330fcc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0fccff33ff80f333cc03f
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 179397357
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7f3103c7331f0c43313cc40313333ccc0330030c0c300cc330c31
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3000c0c330f8cc2f30bc3e3008f0dfc3430df3c400dcc37c02
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 243397357
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc03330cc33303f0cfc00f000c3030c3c300c
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1fcc40f1c3c4331ccc4c313f33fccf0c4f31
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2f008cc2f30b30d3c37ff1cfc4ff10c37f0d
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3fff80c3c30fcfe0ff80fe30fbc3e33f8ffe
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 819397357
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1ccc7c310cc4f31f3330cc333300c00c30300330c31
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3f0fbcc230fb033f008f0dfc3430df3c4c0dcc34cc2
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1331437357
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c33c3f0f3fc0c00c03cc3c0f0000c3c03000cc3ccf0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c0c43c3100cc4f3cc00330f0cc03330ffcc
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c23c008f3023fc08330d033c4f3f13ffc43f0d
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fff3fbf3feffff83f3e0c0fbf03e0ccfbf0fe
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 2611437357
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0c0fbf03e3c008f0f10cc3430c200cc4f0cc0c0c4c00c000c3c0300033000f1
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 3891437357
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc30f30f0cc30333c0ccfc330c00cf003000f0000c3c030c03c000cc
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc400f103cc43f313fcc433313ccc7f0310c0c4f03100cc7f331
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3020c30803023c00bf00230c08330d3cc34c3f1fc3c403f1f0fc7f30d
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03ffc0fcc3f80c0f0f03c303efc0f8f3c2fc30833c2fcf0830fe
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 7731437357
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00c33033ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430310f0c403313f330f3cc33c3000cc3c330ffcc
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c20f308fc023cc08ff020cc343f0d3f3c4f3f13ffc4f002
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ffcfefcffbfffefccfbff3efc0f83c3eff0fbf0fe
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 10291437357
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff030033c0f0f33c3c3f0f30c3c330000c3c030030c3cf30
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331003c4ffcc0c0c43c313c330fccc30c30cf0c00330f3cc
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff020c308f0023f008f3020cc343f0d3f3c4f3f13ffc40002
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffe0303ff0feff3fbf3feff0fbf33e0c0fbf03e0f0fbff3e
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 15411437357
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13ccc7f33100cc4f031fc0c43331fc33000cc3c330c00c000c3c030f00303031
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc3f0f0fcfc3ffc0fbf0c20c0f80c3f0c308f002fc008f30dfc3c4330dfcc34f0c2
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 20531437357
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cd0a3aa2c273428ea8b00150a63e870b3400ea8b09cd003aa2c000031e75140000a63d450000298f18000000000600b3400001800000001d4500540000a1c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5980039a10166754668400000ea2810000f3a8a0400031ea2812ce6751d53000000032812cd07532cf0059800754c0166751d53000031e3281
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22579301180) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a98f38e000a001d0a8059a8ea64d000a0000e38b39800038e0166a65a68400280ea64d000a0052684002b1f49a1000aa65a684002a8ea64d
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d4c797000a7531f3c059a98f45201667531168b399d4c45a2ce6a3a8f1a739a8ea3c6000aa63d0a8b3980ea3c69ce603a8f180598000452
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723416106) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771380025761) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x531e753147500ea63ce751c0038000), (unpackWindows 4 3 5 0x2ce602cc0028000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22579301180) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723416106) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771380025761) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 21811437357
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00c33033ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430310f0c403313f330f3cc33c3000cc3c330ffcc
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c20f308fc023cc08ff020cc343f0d3f3c4f3f13ffc4f002
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fffcfefcffbfffefccfbff3efc0f83c3eff0fbf0fe
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 179477357
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7f3103c7331f0c43313cc70313333ccc0330030c0c300cc330c31
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc330f8cc2f30bc3e3008f3dfcf433df3c703dccf7c02
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 563477357
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333ccccc300ccc3330f0cfc333000c303003c300c
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f130c7c31cf30fccff30331
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff08c3e330bcc23f0bf3df00833d3fc7ff13cf7f02
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fffe330fcc333fbcfe0cf8f3efcf8ffe
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 819477357
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c31f0c43310330ccc00c3030c033ccc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3ef0fbc33fcf7c02f0f433d3cf4cc2
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1203477357
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc330cccf33300c00c30300fc00cc
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc7f3103c7c313f33fcc30c4331
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2330bcc23f0bf3d0fc433d3cf7c02
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccffef0f8cfe0ffbffe
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 7731517357
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30cf0fc3cff030033c0f0000c3c03000cc3ccf0
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c0c43c3100cc4f3cc00330f0cc03330ffcc
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c23c008f3023fc08333d033c4f3f13ffc43f3d
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfff3fbf3feffff83f3e0c0fbf03e0ccfbf0fe
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 9011517357
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c33cff030033ccf0000c3c030f03c3c3f0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43c3100cc4ffcc00330f0cc3cf303031
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c181tll c181tlr
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333ff3feffffbf0fe0c0fbf03eff3f830c23cc08ff020fcf4f3f13ffc4333d3c0083cc2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 10291517357
noncomputable def c182tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1591a4f4900560000d2401589747490000000971400000000600b96000018000011a4c6000005269714
noncomputable def c182tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e58e8d3530b96252eb442e5914bad133963a295b8ce5804a56e339625295b8ce5914a56e0b96012eb44
noncomputable def c182tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544958670264) c182tlll c182tllr
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e7294af2c405c8003cb12e7204af2c40004d2e281000004b8a04000452e2810000e8f726400000032810000e8a5d90b9cba297642e7294a5d9339625d1ed001720025d90b9c81297642e7314a5d900005263281
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 844963536) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce7204a52b80003a34996ce7200252b8b9c800048e0000e8d0c08002800048e000b1a4d23805ca52e8e52e72e8f72c4002812e8e5000b49eb2c405ca5d6cb1000a006b2c4002ba3acb101731a6b2c405cc52e8e5
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa974699f39ca5d14f60000974685cb9cba3466a017297459a805cc69366a003297453d8b9cc52e65a2e7204b9968b9ca52e65a000ae8a58eb39cc5294aece72e8a52b8002800963a000b49a58e805c800066a
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546742428846) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797996924081) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a348d269746297252e025d49a5d14c5294a5204a40048000), (unpackWindows 4 3 5 0x2e7202e40028000), c182t⟩
theorem c182tlll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlll.values = true := by
  decide +kernel
theorem c182tllr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tllr.values = true := by
  decide +kernel
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544958670264) c182tlll c182tllr (by decide +kernel) c182tlll_closed c182tllr_closed
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 844963536) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546742428846) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797996924081) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15411517357
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff0c0fbf03e3c008f0f10ccf430c200cc4f0cc0c0c4c00c000c3c0300033000f1
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 16691517357
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0cf3fc0c00c30c33ccf0000c3c030f03c3c3f0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43c3100cc4ffcc3c3300ccc3cf303031
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc23cc08ff020c3083f3d3cfc4fff10ccf4f002
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fff3feffffbf0fefc0f8333e0fcfbfcfe
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 23091517357
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0cf3fc0c00c30c33ccf0000c3c030f03c3c3f0
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43c3100cc4ffcc3c3300ccc3cf303031
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc308f3023fc083f3d3cfc4fff10ccf4f002
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fff3feffffbf0fe00f08303efc0fbfcfe
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 115557357
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8003330b0f1c037cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 179557357
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc403100c00ccc333031
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc230f8c0203c70f1c034cc2
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 243557357
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100c00ccc333031
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc230f8c02c3c700d0008cc2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 307557357
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8003330b0f1c037cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 435557357
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf10f3c400f10f33003310c3c400cc0c3300330000c0c03030cc00ccc
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3c330c00c33ccfb0003c030c303e3c0f830c200c34c30d0f308333e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 499557357
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc403100c00ccc333031
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc230f8c0203c70f1c034cc2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 563557357
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100c00ccc333031
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330bcc230fb002c3c700d0008c02
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 819557357
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc703100c00ccc330c31
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc230fbc02c3c700d3008cc2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 883557357
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc230f8c02c3c700d330bf31ccc4f31c0c403003330cc0cc40f1
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 947557357
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cfcc2c034cc230f80f13cc7f310cc403003330ccccc70f1
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1139557357
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8033330b0f1c037cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1203557357
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc230fb0c2003700d0308cc2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 115597357
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1333033103c733000c30300cc00cc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033cfbf3e000cc3e0c3730d330bc3e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 179597357
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc703100c00ccc330331
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e300ccc2c3c700d300bcc2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 243597357
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100c00ccc333031
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f308c3e300cc02c3c700dc008cc2
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 307597357
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300cc3ec034cc2f308003
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 435597357
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330313c0c4c031f00c43031f003000cc000c0000c300300031
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003cc00ff0020c308303e0c00b300200cc400f130034f002
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 499597357
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330030000c30030c3083002cc008303e000340331003c40031000c000cc300c4c00d
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 563597357
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3343f1c03730d0f3033100c00f003300f1
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0333f8ffe300cc3e3308fc200f8f3e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 819597357
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc703100c00ccc333c31
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f308c3e30cfc02c3c700d3008cc2
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 883597357
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c00ccc330331
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3e30cccc2c034c02f00bcc2
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 947597357
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333308c3e30cc0f100c00cc0cc700d
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1075597357
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cccc230f80f100c00cc0cc700d
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1139597357
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc3333308c3e3cfb00dcc3433100c00cc03c40cd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1203597357
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3343f1c03730d0f3033100c03f003300f1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3333f8ffe30ccf3e3308fc230f80fe
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 115637357
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7f3103c7331f0c43313cc70313333ccc0330030c0c300cc330c31
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc330f8cc2f30bc3e3008f3dfcf433df3c703dccf7c02
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 179637357
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fcc230f8c02c3c703d330bf31ccc4f31c0c403003330cc0cc40f1
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 243637357
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100c00ccc333031
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fcc230f8c02c3c703dc008cc2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 307637357
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00fcc2c0f4cc230f80f13cc7f310cc403003330ccccc70f1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 435637357
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc703130c7c3103330cc00c000cc030031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300ccc2f308c3ec0f4c02fcc40f1c3c7c02
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 499637357
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03f308c3ec0f70f100f4cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 819637357
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc703100c00ccc333c31
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcc230fbc02c3c703d3008cc2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 883637357
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc703100c00ccc330331
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcc230fbc02c3c703d3008cc2
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 947637357
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330f8c33330b0f1c0f7cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1075637357
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8c33330b0f1c0f7cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 115677357
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc7331c33303100c300c0330c31
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fcc230f8cc3300bc0203c70f1c0f4cc2
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 179677357
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ccc230f80f100c00cc0cc703d
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 243677357
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff703d03c43f1c3f40cc0f303f000c0cf03fc0331
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3cff8ffe330f0fe33f8c3e3f0b03e03f83fe
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 435677357
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc31303300ccc33330330c000c0033000c3000cc
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3d300f7c03d030f40cf10ccc400f1303c4ccf1
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303e0f308fcc20c0f830c230cf7c33d0cc08f0c2
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30cf0c30f30c00c3cf0f8333ecccf830c3
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 499677357
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c3e3cfb03d0cf433100c00cc03c733d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 563677357
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43f1c0f733d0f3033100c00f003300f1
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc333f8ffe330c33e3308fc230f8f3e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 883677357
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3fcf80f3f0f8cc230f8f3e0cf40f1c0f4ccc00c00cc0cc733d
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1075677357
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccfc2cff4cc230f80f1c0f43cc00c00cc0cc70fd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1139677357
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f433100c00cc0f300f1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcccfe3308fc230f8ffe
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1203677357
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c43f1c0f43cc00c03f00330331
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccffe33cccfe3308fc230f83fe
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1331717357
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c7331c0c43313cc40ccc333cf000c0cf00030031
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f03e330bcc230f8002c008fcd0f373cdff34c02
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 3891717357
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34cc20cc40f10fc4ff00330cf000c00f00fc03cc
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fecff8ffe03fb0fe00fb03e30f8cfe
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 7731717357
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e033cc3e330b03eccf833103c4cf000c033003303cd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 9011717357
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc2c0f8c3e0cc40f100c0cf003303cd
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 10291717357
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30203083f10cc40f10f34ff00330cf000c00f00fc03cc
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3f3fe33f83fe3ff8c3e03f803e0f08fc2c0fb0fe
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 16691717357
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc2c0f8c3e0cc40f100c0cf003303cd
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 20531717357
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c43f13fc00cc00c0cf00fc03cc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8ffe03ff0fe3f0b03e30f8cfe
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 21811717357
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10fc40cc00c0cf03fc03cc
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8ffe03ff0fe3f0b03e30f8cfe
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 23091717357
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd330833103c43f13fc00cc00c0cf00fc03cc
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3fecff8ffe03fb0fe3f0b03e30f8cfe
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 115757357
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc0cc40f10fc0ff000c00f033c00cc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fb3fe3ff8c3e3308fc2c0fb0fe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 179757357
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10fc40cc00c0cf03fc03cc
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f3fe3ffb0fe3f0b03e30f8cfe
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 243757357
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf340c20cc40f10fc4ff00330cf000c00f00fc03cc
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff830333f83fecff8c3e03f803e0f08fc2c0fb0fe
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 435757357
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f0fecffb33ec0f8c3e3cf8cc203c43cd033003033c0ff00cc4fc2
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 563757357
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc20c080c20f340f10fc40020f30ff00330cf000c00f00fc0331
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83030ffb0fe33fb3fe3cf833eccfb03e3f0803e30f80fe
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 627757357
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080f10f340cc00c0cf03fc0331
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f3fe000cf3ec0f8c3eccfb0fe
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 755757357
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff833330f8fc2c0fb0fe0f3433103c4ff000c0cf00330cc2
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 883757357
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff833330f8fc2c0fb0fe0f3433103c4ff000c0cf00330cc2
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1075757357
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c43f13fc00cc00c00f033c03cc
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccfecff8ffeccf8f3e3f0b03e30fb0fe
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1139757357
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0fecffb33ec0f8c3e3cf8cc203c43cd033003033c0ff00cc4fc2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1203757357
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc203c43f10f340cc0f30cf000c00f03fc0331
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ccf0fe33fb3fe0cfb33e00fb03e30f8f3e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1267757357
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc203c43cd33080cc00c0cf03fc0331
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cf0fe30fb33e3cfb3fe
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1331797357
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c7331f0c43313cc40ccc333cf000c0cf0c030c31
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f03e330bcc230f8002c008ffd0ff73fdfff7c02
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 3891797357
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccc2c0f8c3e0cc40f100c0cf003303fd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 10291797357
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd330833103c43f13fc00cc00c00f033c03cc
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccfecff8ffeccf8f3ec0f8c3e0cfb0fe
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 20531797357
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fff3fe33fcc3e3f0b03ec3f83fd0cc40f1033003033c0ff00f30cc2
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 21811797357
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccc2c0f8c3e0cc40f100c0cf003303fd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 23091797357
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433103c43f13fc00cc00c0cf00fc03cc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff3fe3ff8cffc3f8cfe3f0b03e30f83fe
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 115837357
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3c3fb3fec0f8cc23f08c3e03c43cc0cc4ff000c0cf003303fd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 179837357
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3c3fb3fec0f8cc23f08c3e03f433103c4ff000c0cf003303fd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 243837357
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433103c43f13fc00cc00c0cf00fc03cc
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fecff8ffe03fb0fe3f0b03e30f8cfe
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 435837357
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff433103c4ff000c033033c00cc
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fecffb33e3f0b03e30f8f3e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 499837357
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83c330f8fc2c0fb0fe0ff433103c4ff000c0cf00330cc2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
