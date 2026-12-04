import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1252M : Machine 4 := unpackMachine4 72293397
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0f3f003fc0cff030fc033f0000c0f03000fc333f0
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1300c400f103fc40fcc3ffc003cc30f30cfcc
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff40ffd33ff7cffdcc3f4c3fd303f7c0fd0c3f7c3fd
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f033ff380f030fc0cf3cecc0c8300e0cf383fce
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 136293397
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c0f0300c3c033f0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f40ff133fc403f130f30c031003c4c3f1
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cffdcc0c8c3fd0c3f730fd00ff40ffd
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c3fcecc33833ceccf3b3fce
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 392293397
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca05576d62eac80154eac5d700550000281015401c5c5000045d2714000000006014538000180000127206015768e2eac8
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb58ba4acaabc5d26ba0000e93900c0028e2e92b2a8a0000e08002800050e2a8a000e2740553a4eba12aaf17562d4002c9c850e
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59781761) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22eac5d2756201c5d27562e1c5d27200018000), (unpackWindows 5 3 5 0x1557015455140028000), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59781761) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 456293397
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da32810001468ca04002aa8f9a001500000a0400000032810000aa3460005400715140000000060105380001800000f9b4600002be6f9a0
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa8d40e000a38aa88ca828000382000a0001038002be6d40e015137cded405451f37b5000147cda5400045546952a0a000e27405445547b5
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81737365) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x115528f9cdf300e2aa3df37aa8d7cda38a80018000), (unpackWindows 4 3 5 0x15054140028000), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81737365) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 712293397
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf133f30c03130f30fff000f300fcc0ffc0f3f003fc033f0000c0f030ccfc33ff0
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3303ccc3f330cf3b30320c0383fce0fff40ffd33ff730fd303f430fd30ff73ffd
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 1032293397
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33cf00cfc333f0cc3c00cf0000c0f0300c3c03cf0
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f400f100fc40ff100f30c3cccffc00ccc33330c031
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c3fd03ff4cffdcc3f4ccfd33cf4c0fd0c3f403fd
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf333303ccc3f330ff3803330c3383cce0cf383333
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 1096293397
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc003f00cfc333f0cc3c03cf0000c0f0300c3c33cf0
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c3f103fc4cff1300c400f1cffc003cc30f300cf1
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c3fd03ff4cffd033f4ccfd303f430fdcc3f403fd
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf3fce03ccc3f330cf3b33ce0fc3b30cecf3383fce
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 1160293397
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacd4a040002a3569501500000a0400000032810001568ca04002cd51aa0000b1ac6a8000046ad180000000006010538000180015001cd4500004d59ab8
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd59456000a39aae8c002800040e000b1ab50380004d57716001c39ab3740540e6a8e52a0a000e6740542a358b5015158d62d4a828000382
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90396309) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26acd635546a01ce358cd518d5a39a80018000), (unpackWindows 4 3 5 0x15054140028000), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90396309) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 2568293497
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13ff3ffcc0c70f1
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ffce333bcce3f38ccf
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 3848293497
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e333cc32c3c4cfdc038031c0c43fc00c3c30cff00f1
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 8968293497
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c0f0300c3c00cf0
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d003c403f103fc4c3fc0ffc33ff000ff0c031
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff730fd30cf4c0fd0c3f4ccfd
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0c33f30cf0f33c33ce0c03830ce0f3383fce
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 10248293497
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e333cc0e33f4c320c3b03103c43fc00c3c30cff30f1
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 15368293497
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4ffcfff3031f3f03fc00c3c3033f33fc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc0ef0fccfff3f4c32c3c7c3d33f7c32
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 16648293497
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0e33fcc3233f7cfd30380f1fff3031cff0030f0c03fc3ff30f1
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 20488293497
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e33ff0f133f4c32cff303100c3c300ff00f1
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 21768293497
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13ff3ffcc0c70f1
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1267tll c1267tlr
noncomputable def c1267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffffce333bcce3f38cff
noncomputable def c1267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1267trl c1267trr
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267trl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267trl.values = true := by
  decide +kernel
theorem c1267trr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267trr.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1267trl c1267trr (by decide +kernel) c1267trl_closed c1267trr_closed
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 23048293497
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0ff0ffc03fcf3c03f000c3c3033c33f0
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70f1fff303103c43f1
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3ff7ffd30c83fdc3f4cfdf3f73fd
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcef3383cecf3bfce
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 72293597
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c330cb0f133f4c0ec0c43fccff00fc00c3c30c3f00f1
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 136293597
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1303f4c03100ff0c3fc003c40ff00ffc033f0000c0f030ccfc33ff0
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf383fce03f0ccffdcc0c8c3fdcc3f403fd03ff4300e
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 200293597
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff003fc0cff00ffc033f0ccfc003f0000c0f03030fc0f3f0
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fdcffc400fdc03f400f103fc4cffc30ff00ffc300c43ff1
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfff7303233ff7cffd0fff7c3fd03ff703fdcc3f403fd30ff70ffd
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c3fce3ff380fc33cf380fce00f38c3ce0cf38cfce
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 392293597
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0033c03fc033f0ccfc03ff00f3c030f0cc3c00330000c0f03003cc33cf0
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff1300f4c3f1033c4ccf103fc4c031003c403fc03cf0cf3c30ff0c0f1
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0c038cffdcc0cb300e30ff4ccfd00ff430fd33cf4c0fdcc3f40ffd
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0f3cc30330c3cc303f0f33ce0ff3b3ccecfc3b30ce0cf3b3fce
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 456293597
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da32810001468ca04002ae8f9a001500000a0400000032810000ba3460005400715940000000060105380001800000f9b4600002be6f9a0
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ae8d40e000a38ae88ca828000382000a0001038002be6d40e015137cded405451f37b5000147cda5400045746952a0a000e27405445747b5
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81737365) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x115d28f9cdf300e2ba3df37ae8d7cda38ac0018000), (unpackWindows 4 3 5 0x15054140028000), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81737365) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 520293597
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff003fcc0ff33ff033fc03ff03ffc00ff0ccfc0f3f0cc3c000303c0c030f00cfc30ff0
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4c0fdf03f73ff133fc43ff1300f40ff100fc703f1003c70ffc33ff0c031c03c70ff1
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc8cf320fcc80f32cfff73032c3ccbcffdc3ff4cffdf0ff403fdc0ff4c3fd03ff43ffd
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0f3fce3ff3b0fc33cf3833ceccf38cf0e03c3b0f0e0c3383fce
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 840293597
noncomputable def c1275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc03ff0cffc333f0000c0f0300cfc0f3f0
noncomputable def c1275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f40ff1303f4c03130ff00ffc33ff000f1
noncomputable def c1275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1275tll c1275tlr
noncomputable def c1275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff7cffd0fff40ffdcc3f4c3fdf0ff4cffd
noncomputable def c1275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcc0ff30ffcc3fce0c03833ce3cf38ffce
noncomputable def c1275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1275trl c1275trr
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1275t⟩
theorem c1275tll_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tll.values = true := by
  decide +kernel
theorem c1275tlr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tlr.values = true := by
  decide +kernel
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1275tll c1275tlr (by decide +kernel) c1275tll_closed c1275tlr_closed
theorem c1275trl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275trl.values = true := by
  decide +kernel
theorem c1275trr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275trr.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1275trl c1275trr (by decide +kernel) c1275trl_closed c1275trr_closed
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 1032293597
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff0c3fc33ff00ff00ffc033f0000c0f030ccfc33ff0
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc3fce0c03833ce03fcc0ffd33ff730fd303f430fd30ff73032
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 1096293597
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff100ff0c3fc300c40ff00ffc033f0000c0f030ccfc33ff0
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cf383fce03fcccffdcc0c8c3fd0c3f730fd03ff4300e
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 1160293597
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcd4a040002e3569501500000a0400000032810001568ca04002cd71aa0000b1ac6a8000046ad180000000006010538000180015001cd6500004d79ab8
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd79456000a39aee8c002800040e000b1ab50380004d77716001c39af3740540e6b8e52a0a000e6740542e358b5015158d62d4a828000382
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90396309) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26bcd6355c6a01ce358cd718d5a39ac0018000), (unpackWindows 4 3 5 0x15054140028000), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90396309) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 8301217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4ff10fc73f1ffc70f133c703100c3c3003c7cf1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcef038ccef33bffd30cb3fdf3f43fd3ff4c0e
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 1288309297
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0f3b3cecfc8c320fc8c0e03f40f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 2568309297
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c3cecf3b3f230c83f230380fd03c70f100c4030f0c0cccc0c4cfd
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 3848309297
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7cccc0c7c3000c0c3033300f1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec03c3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 7688309297
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd3333ccc00c0c30f0c3031
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec03c3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8968309297
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f703130c4ccc00c3c30f333c31
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b00f0f3b3ce3f38ff2ffc83f230cbc32cfc8c0e
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 10248309297
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0f3b3cecfc8c320fc8c0e03f40f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14088309297
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd3333ccc00c0c30f0c3031
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0fc3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 15368309297
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f703130c4ccc00c3c30f3300f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0fc3cecf38fce3fcbff2f0c83f2cfc8c0e
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 16648309297
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f0f3b3cecfc8c320fc8c0e03f40f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 20488309297
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff03333cf000c3c3033c0ff0
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f70f1ff3303103c40fd
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1289tll c1289tlr
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce0f3b3ceff3bff2cfc8ff230cb3fd3ff7ffd0fc8c0e
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 21768309297
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd33c7cf103f703103c4ccc00c3c30f3330f1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f3bff2303b3f230c83f23fcbc0e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1288309497
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7cf1c3c4cf103f7cfcc0c7c3000c303033f00f1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc0f0f3b3ce3f3bff2303b3f230c83f23fcbc0e
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 2568309497
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf3f303100c3c3033f00f1
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3ce3f3bfceffc8c0e0fcb3f23fc83ce
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 3848309497
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7cfcc0c7c3000c0c3033f00f1
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef03c3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 10248309497
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0f3b3cecfc8c320fc8c0e03f40f1c3c4cfc00c3c30c0c4cfd
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 14088309497
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf3f303100c3c3033f00f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3ce3f3bfceffc8c0e0fcb3f23fc83ce
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 15368309497
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7031f0c4cfc00c3c30f3f00f1
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce3fcbff2f0c83f2cfc8c0e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 16648309497
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf3f303100c3c3033f00f1
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce3fcbff2f0c83f2cfc8c0e
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 20488309497
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f3b3cecfc8c320fc8c0e03f40f1c3c4cfc00c3c30c0c4cfd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 21768309497
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f3b3cecfc8c320fc8c0e03f40f1c3c4cfc00c3c30c0c4cfd
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1288317237
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f4c32303b03103c400c00c3c3003330f1
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1288317277
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00e33f4c32303b03103c40cc00c3c3000c70f1
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 1288317297
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf30c8c0e003c0f1c3c40cc00c3c30c0c4cfd
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 1288317337
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf10f3c4c0f1300c400f1f03c7c330003300330000c0f03030cc300cc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3ff30e0cc38f30e00f3f30320c03830fd3f3c7fcf1cc3f7300e
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 1288317357
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70310cc7331f0300cc00c3c300030031
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ccf230f4cfd30c8c0e
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1288317437
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f4c32303b03103c4c3c00c3c3003f30f1
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 1288317457
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c3103c70f103f30fc00c3c3000f3031
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30380cff3f4c32f0cb0cf
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1288317477
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ccfd30c8c0ec0c40f100c3c3003f30f1
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1288317497
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf103f30fc00c3030f0c3031
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc0ef3f4c323038c0f
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 2760317217
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d03f703100c3c3000c40f1
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0f0f3c30f3c0c30038c0e033b0c3
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 2824317217
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d03f703100c3c3000c40f1
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3c3c330380c3c30f3c3
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 3080317217
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff4cfd0ff40fd0fc703dc3f40f1ffc3031f3c0030f0c0cf03fc30f1
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3f0c3cf0f0cfce330f3c3cc38c0e0c3b33230c83323cc8cce
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 3400317217
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c0ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfffcc3cfcf3c3f3cfcccf3333bccef3ccff3
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 3464317217
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c0ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 3656317217
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c3c30c0c70f1
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc0f40fdc3f7cfd
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1314tll c1314tlr
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fcf3ff38cf3f338c323038cce3f383f3
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 3976317217
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf030cc0e033b0c333f70f100f703100c3c3003c4c32
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 4040317217
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0c30f3c0ce0038c0e030ccfdc3c403dc0c4030f0c003103c4c32
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 4104317217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cb0fd00f40fd33f703103c7c3000c0c3000c70f1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf003c0cfc33c3c3cf0c0c330380cec30cfc3
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 4232317217
noncomputable def c1318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1f0cc0c031003c70330000c0f03000cc0c330
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1f03c40cf1c33c7ccf1
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1318tll c1318tlr
noncomputable def c1318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ecc038330eccc3b3032000f430fdcc3f4300e
noncomputable def c1318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3f03cf30f3f00c30033b00ce0030c03cf
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1318t⟩
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tll.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlr.values = true := by
  decide +kernel
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trl.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trr.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 4360317217
noncomputable def c1319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c1319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff70fd00f703d03f4cfd
noncomputable def c1319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1319tll c1319tlr
noncomputable def c1319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cecc380ce3338c0e0ccb3323cc830e
noncomputable def c1319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cfc30f3c3c3030f0c3330f3c3
noncomputable def c1319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1319trl c1319trr
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1319t⟩
theorem c1319tll_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tll.values = true := by
  decide +kernel
theorem c1319tlr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tlr.values = true := by
  decide +kernel
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1319tll c1319tlr (by decide +kernel) c1319tll_closed c1319tlr_closed
theorem c1319trl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319trl.values = true := by
  decide +kernel
theorem c1319trr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319trr.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1319trl c1319trr (by decide +kernel) c1319trl_closed c1319trr_closed
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 4424317217
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800060e2b1c000e138ac2800399d001cba5e794ac2800038201580000a04000000328100000000601853800018003b205d2fa18e8000058d
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b1c002e90c002ae9aa3300014bcf4ec0560174d3b000179e900c05600737170000842100c000690840300013d2100c0005354717
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1927916754) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xba6af3d2e9702e94bcc005cf48d21084200018000), (unpackWindows 6 3 5 0xac7000e015856140028000), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1927916754) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 4616317217
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d30f703100c3c3000c40f1
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c0f30038c0e033b0f3
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 4680317217
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf03ccc0e033b0f333f70f100f703100c3c3003c4c32
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 4744317217
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ec0c8c3233f40fdc3f7cfdc3c703103c7c3000c0c3000c403d
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33cc0f333c3cf3fcc3f3cfcc0f3033b0cec3cfff3
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 4936317217
noncomputable def c1324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf73f13fc7ff103c70f100c3c30c0c43f1
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1324tll c1324tlr
noncomputable def c1324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfceff380f3f3383ce033b0ce333b3ce
noncomputable def c1324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3f3cc3f3cfcfff3
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tll.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tlr.values = true := by
  decide +kernel
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trl.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trr.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 5064317217
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fd33f43fd03c70f100c3c30c0c403d
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfccff30f3f0f303383ce03cc3f3
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 5192317217
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f3038003033f0f133f703100c3c3003c4c32
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 5256317217
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc0e000c0cf33f40f1c3c403100c3c30c0c4c32
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 5320317217
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cb0fd00f40fd33f703103c7c3000c0c3000c70f1
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fcf0cfc3033c0c3c30f0ce30380ce000c3c3
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 5512317217
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc0c40f100c3030f0c30f1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf303bc0e000f0cf
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 5576317217
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc0e000c0cf33f40f1c3c403100c3c30c0c4c32
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 5640317217
noncomputable def c1331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff0c0c4cf000c0c30f0c3cf0
noncomputable def c1331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320ff73fd3ff70fd0fc703d03f4cfd
noncomputable def c1331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1331tll c1331tlr
noncomputable def c1331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce0c3b30e3338f3230c8332ccc8c0e
noncomputable def c1331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3cfc3330c3c3cf0c00f
noncomputable def c1331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1331trl c1331trr
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tll_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tll.values = true := by
  decide +kernel
theorem c1331tlr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tlr.values = true := by
  decide +kernel
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1331tll c1331tlr (by decide +kernel) c1331tll_closed c1331tlr_closed
theorem c1331trl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331trl.values = true := by
  decide +kernel
theorem c1331trr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331trr.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1331trl c1331trr (by decide +kernel) c1331trl_closed c1331trr_closed
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 5896317217
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f4c3100c3c30c0c40f1
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3038033003f0cf
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5960317217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f3038033033f0f133f703100c3c3003c4c32
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 6216317217
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f3038033033f0f133f703100c3c3003c4c32
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 7816317217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fd303f430fd33cf4c3f1300f400fd003c73f30300c40f30000c0f0300fcc00cf1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cfccf0c03cf00f0c3cc3cf30c33c30c30f30cecf338300e333f730320fc3b30c3
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 7880317217
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca065dc0eb0bc801580000a07b890000281000a3ac2ec008c0eb0bc8000000006018538000180914e00006019dc0eb0bc8
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45617de1eed801d7b051890075ec102243ac17771228003a9d9764000163400056177952b0a000ea751b60075ec1
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776237413773) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4ba000e55808c0eb092e0011585e4fb6ce8003956000a00018399dc000092ec4bb585f784ac28000382c48a0000e0a5dc000092e
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4560bc4bee2401d605f6ce800bc4bc4ba002f12c056007581767763ac197a5dd8eb065e00010bbd00d1890075817
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37999019614) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766373940705) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x561700ea3ac00018000), (unpackWindows 18 3 5 0x312eed9d9776ceec08dcbb867700463b892312eed88db00560008c48a56140028000), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776237413773) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37999019614) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766373940705) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 7944317217
noncomputable def c1337tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb3e0053ba0acf8ef0cb0fb3e3bc32c0acf8014ee800010cd3a8000053b4ea000000000601853800018067ce00006000028ef0cb0
noncomputable def c1337tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x67e40001634000000328100019a74a04000769d2812b3f4ed3ba3ecfd3b4ee82b3f0cd3ba3ecfc334ee8000b4ed3ba00560000281
noncomputable def c1337tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741560040) c1337tlll c1337tllr
noncomputable def c1337tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1580a77f459f60000fd101597867f459f65e19fd12b3e000ee77ecf8003b9d00019a75e54000769d7952b0a000ee759f60077fc1
noncomputable def c1337tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56669d7fd67d97865ff4056029d7fd67d80a75ff59f6769dfd101599a77f459f6669dfd10159da77f440565e197fd
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784024784849) c1337tlrl c1337tlrr
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98670485) c1337tll c1337tlr
noncomputable def c1337trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb3e00519d8acf8ef0666fb3e3bc1998acf8014676fb3e0000e08002800060e0159da75ff59f6769d7fd2b0a0000e0becf800395e
noncomputable def c1337trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb0cbf4cc00053af403015801de05d9fd0000a2f2b3f4ed19dbecfd3b46762b3f0cd19dbecfc334676000b4ed19d8000432f403
noncomputable def c1337trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741557878) c1337trll c1337trlr
noncomputable def c1337trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x67f40a768fd9fd5e19a3f00100a768fc05d029da3ffb3f4ebf4cc0045e19a3ffb3f0cbf4cc002d3afd332b3f4ebf4cc05d5e19a3f
noncomputable def c1337trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19f6007787f2b3e002f52fecf800bd4b015801de1fc05d769da3f01759a768fd9fd669da3f0011da768fd9fd769da3f
noncomputable def c1337trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1181342271) c1337trrl c1337trrr
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742965574963) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784129640445) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1da7734e829dbc3201de9da433400283bc00018000), (unpackWindows 7 3 5 0x1f67cacfb3ec015856140028000), c1337t⟩
theorem c1337tlll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlll.values = true := by
  decide +kernel
theorem c1337tllr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tllr.values = true := by
  decide +kernel
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741560040) c1337tlll c1337tllr (by decide +kernel) c1337tlll_closed c1337tllr_closed
theorem c1337tlrl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlrl.values = true := by
  decide +kernel
theorem c1337tlrr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlrr.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784024784849) c1337tlrl c1337tlrr (by decide +kernel) c1337tlrl_closed c1337tlrr_closed
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98670485) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trll.values = true := by
  decide +kernel
theorem c1337trlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trlr.values = true := by
  decide +kernel
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741557878) c1337trll c1337trlr (by decide +kernel) c1337trll_closed c1337trlr_closed
theorem c1337trrl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trrl.values = true := by
  decide +kernel
theorem c1337trrr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trrr.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1181342271) c1337trrl c1337trrr (by decide +kernel) c1337trrl_closed c1337trrr_closed
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742965574963) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784129640445) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 8200317217
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a000e27405500002810000000ca0400045d3695000edac6a80003c6b1aa0000000006014538000180000ee9b6a800028e2e9a8
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500717170000e9b500c00036b140300011ac500c0005628382000158d6274aa28000382000136a0e08002800050e
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81483933) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1acdb58ba71ac5b5880711c5ce9b40018000), (unpackWindows 4 3 5 0x15455140028000), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81483933) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 8264317217
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9b500c05500717170000d42100c002800050e0000842100c0004da84032a8a000e27400000032810001174da540028e2e9a800000000601453800018001540000a04aa28000382
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45d300e238b9d36cda86a1084200018000), (unpackWindows 4 3 5 0x15455140028000), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
