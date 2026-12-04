import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1706M : Machine 4 := unpackMachine4 5349197217
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf200cbc3233340cdc337ccdc3c7c3103c7c3000c0c3030c4c0d
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc03f0c3003c30ffc0f3033c0c00300f8c3e0c0c0c3
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 5349357217
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c30f00f8c3e0c0c0cd3337c3000c0c3003c40f2
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 5349517217
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb0cd333403203c70f100c0c30f0c00cd
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cf03030cc0f300c30300f8c3ec00f303
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 5350157217
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c030f0c0f80ff2000f80303003c800cd0c334f030000c03030003c403f2
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 5539277217
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3cf8fcd30f80c303c7cf0ffc033000c3c30fcc0ccd
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 5603597217
noncomputable def c1711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc703100c3c3000c4c31
noncomputable def c1711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d333700d03c70f10034c0d
noncomputable def c1711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1711tll c1711tlr
noncomputable def c1711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c00cc03f00cc3ef008cc2f308003
noncomputable def c1711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f003f00f303c30f
noncomputable def c1711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c1711trl c1711trr
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711tll_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tll.values = true := by
  decide +kernel
theorem c1711tlr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tlr.values = true := by
  decide +kernel
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1711tll c1711tlr (by decide +kernel) c1711tll_closed c1711tlr_closed
theorem c1711trl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711trl.values = true := by
  decide +kernel
theorem c1711trr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711trr.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c1711trl c1711trr (by decide +kernel) c1711trl_closed c1711trr_closed
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 5603757217
noncomputable def c1712tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6f0000ec940000070db12e1c000ec95d870003b259e1c000ec94000000328100014518a070e48000180000000006000548000180de1200006000028003b25
noncomputable def c1712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e761c0001239d398ed49e19ce63b527840000ed456d01663b527870e98ed49e12e1c3b52785d870ed49e19e1c3b52784b398ed49e1
noncomputable def c1712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686639585) c1712tll c1712tlr
noncomputable def c1712trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27398076c52c3b0000dd6b0e98076c522ce601db149d398076c520036000f108b870076c5206f00001238002da8ac1a01703b51ca80598076c52
noncomputable def c1712trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6000385b003601da98cb3c0076a3b74f001da8ee73c0076a3b000001d985c05c0076a3b74f0000dd6a73c000375a00016a28c0f0ec0076a3b
noncomputable def c1712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772020385626) c1712trl c1712trr
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716298380430) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761da96a280018000), (unpackWindows 17 3 5 0x1b06f139e1d3c1678c3b002e2739ba732ce7874c059cf0e761c5c380028000), c1712t⟩
theorem c1712tll_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tll.values = true := by
  decide +kernel
theorem c1712tlr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tlr.values = true := by
  decide +kernel
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686639585) c1712tll c1712tlr (by decide +kernel) c1712tll_closed c1712tlr_closed
theorem c1712trl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trl.values = true := by
  decide +kernel
theorem c1712trr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trr.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772020385626) c1712trl c1712trr (by decide +kernel) c1712trl_closed c1712trr_closed
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716298380430) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 5605197217
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f3103c7c0df0c433100c3c3030c4f31
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30fc00c0c333cbcf230fb0c3
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 5605357217
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334f3100c3c300cc7f31
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c0c3f3c8c3ef0fb0c3
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 5667597217
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e030cccd00c3c3003c4302
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 5667757217
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c030f0c0f800c2000f803030300800cd0c334f030000c03030003c40302
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 5668237217
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3cf830230f80c33337ff003c7f3000c3c30f3c0fcd
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 5669197217
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccdf334cf100c3c3003c7cf1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c0c3fcc8c3ef0fb0c3
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 5669357217
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83323cc8ccd00c3c3003c7ccd
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c0c3f3c8c3ef0fb0c3
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 5669997217
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3cf833230f80c33337ff003c7f3000c3c30f3c0fcd
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 5670157217
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c30f0cc3e03c83f23cf8fcd03c4ccdf3c0030f0c3f30ffc0332
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 5923437217
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c4c0d30c40f100c3030f0c30f1
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30f03cf0f330fbc3e00cc00f
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 5923597217
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c0d3337ccd30c40f100c3c30c0c70f1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f30f803303cf00f
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 5923757217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400203c70f100c3c3030c4c0d
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f30f803303cf00f
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 5923917217
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf337c0203c70f100c3c3030c4c0d
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00fc0cc0f3c3cf00f
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 5924397217
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f803303ccc0d3334c3100c3c3003c7c02
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 5924557217
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f803303ccc0d3334c3100c3c3003c7c02
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 5924717217
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008c0d33340f100c3c3030c70f1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0f0c3c00f00cf03303cf00f
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 5925037217
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323034ccdf3340f100c3c3030c70f1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 5925197217
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c0d3337ccdf0c40f100c3c3030c70f1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 5925357217
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323034ccdf3340f100c3c3030c70f1
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 5925517217
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c0d3337ccdf0c40f100c3c3030c70f1
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f00cfc3303cf00f
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 5925997217
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f803303ccc0d3334c3100c3c3003c7c32
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 5926317217
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30fcc3c00f00cc0f3c03fc323034ccd03c4030f0c0c31c3c4c3e
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 5987277217
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30f80f303c4030f0c0ccd
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 6179277357
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7cccf033f0cff33cf00fc3f3000c3c3003c3ff0
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c0f300cc3330fccf3e33f8fcd3c34ccd30f8ffe
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 6179277377
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3c30f3c3ff0
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ff80f30fccf3e3334fcd30f8cfe
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 6179277457
noncomputable def c1738tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f00ff03ffc003f0000c0f0303c3c0f3f0
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf37f0cd0cf37f00d3fff000f103fc430cd
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1738tll c1738tlr
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3cf30f03c3cf00f03fcfcff300c3c03f3003cfc0f30fffbffcd0c0f833fef00cfc3f3
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1738t⟩
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tll.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tlr.values = true := by
  decide +kernel
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 6179277477
noncomputable def c1739tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c4e000e2d00538db38b4000001b66a0000366d9a8014e000e2d0f13806d9a0014ed9b6680f138000180000000006000538000180014e01b6680f13b66d9a0
noncomputable def c1739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x89e236cdc74002cdb371d89e2000dc740028db371d29e236cdc740004db3281000a000dc740000003281014f36ce2d0f13cdb38b4000036cca04a78800371d
noncomputable def c1739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036041009332) c1739tll c1739tlr
noncomputable def c1739trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b945c000366e517000ad9b4f38a78b66d3ce89e2d9b4f38002806d3ce29e201b4f38a78800038e89e336cdc74002800038e89e20000e3a278806d3ce
noncomputable def c1739trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14ed9b911cf13b66e447001536cdaec053806e4473c4e01b911c0050db36bb29d136cdaeca740db36bb89d0000daec00500036bb89d036cdaee2744db36bb
noncomputable def c1739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 718333294267) c1739trl c1739trr
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719622715165) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d98db36cda01b40018000), (unpackWindows 6 3 5 0x227894f13c4e029c0028000), c1739t⟩
theorem c1739tll_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tll.values = true := by
  decide +kernel
theorem c1739tlr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tlr.values = true := by
  decide +kernel
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036041009332) c1739tll c1739tlr (by decide +kernel) c1739tll_closed c1739tlr_closed
theorem c1739trl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739trl.values = true := by
  decide +kernel
theorem c1739trr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739trr.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 718333294267) c1739trl c1739trr (by decide +kernel) c1739trl_closed c1739trr_closed
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719622715165) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 6179277577
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03cc3f333f8ccd30f8ffe03c7cfcfff03f000c3c30f0f03f1
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 6307597217
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333400d0c340cdf3c3ff000c3c30fcc00f1
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c33303cc3f330f8f3e3f340c20f08033
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 6307917217
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c0cf00cc0f3003c0c20f080f100c3c303334c3e
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 6308237217
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03cc3f330f8fcd0f08f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 6308397217
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0331
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00cc0f30fccc3e33083c23f08f3e
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 6308557217
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f30fccc3e0c083c23cf8fcd03c4ccdf3c0030f0c3f30ffc0002
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 6308717217
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f30fccf3e0f08c3e0cccfcd03c4ccdf3c0030f0c3f30ffc00c2
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 6309197217
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e03ccccd00c3c3003c43f2
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 6309517217
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8cf2f3cb3f203c8ccdf3340f100c3c30c3c70f2
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0f0c3f30ffc3f00f303c0f300cf033c3cfc0f
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 6310157217
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f80f30fccccd00c3c3003c43f2
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 6310317217
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f80f30fccccd00c3c3003c43f2
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 7715277217
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0c3cccd3f34c3ef3c3ff000c3c30fcc00f1
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 8995437277
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc400f13f0c7fc31f03c7c0f0fc030f030000c30030303c00c31
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc30fcc0f8f0fefc3f83302fcc0b30cdfcfc430cdf0008303e
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 8995437337
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c0f8f0fe0c33400f10cfc43302fc030300c3c030c0f0000c0f030000300c31
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 8995437537
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff033fc3cff00ffc03fc3f03c000c0f030303c0f0fc
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf0fe0cff83ffe0c3343302003c433f103fc4303e
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 8995437577
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f8030f0c33433020c0f80c31003c4c0f0000c0f030fc0f033f1
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 8995597217
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c7fc31003c4c0f10f0c73c31000c0f030030c4fc31
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30fcc0f8030f30c3ff302cc33433023cc08303e
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 9123757217
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33400cdc033400f13f0c7fc31c03c43c31330c7cc31030c400300c0c0f030c30c73c31
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c3f030f30c3fc303c0c0cc30300c3c303ef030b003efcc083302ccc08f302303080303
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 9187757217
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c31330c7cc310f0c40c31000c030303c0c30c31
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0830cdcc33400cdff0c400f1c03c700cd
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fbc0c2000fb00c23cc0bf30200308c0c2
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3f030f30c3fc30300c0f030330c0c030f
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 9251757217
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c70c31330c7cc31000c70031000c030303c0c00c31
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000830cdcc3340002c03c400cd3f0c7fc31003c700cd
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc0c2c00f8303e3cc0bf3020c0083302ccc08c0c2
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f00c3f030f30c3f00c330c0fc3030030c000f
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 9379757217
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xba80003b2500016a4d4540028003b2500003b30a0400000032810000a30ca0400066cc281000a3b527a0054d26ac98d4136a4dea3504800018000000000600054800018000013518600002bed49e8
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x17401da90c05d4df6a43000001d985cba8526a4e6000149a8c0c0002b366170174000e1680028076d32000aacdb4c8ba8000048e000b3566c94002800048e000b351923805d4d5985a
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801097841445) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9ab2acda6fb00767da83b52d49d26fa4d535180018000), (unpackWindows 4 3 5 0x1745d400028000), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801097841445) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 9443757217
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33400cdc033400f13f0c7fc31c03c43c31330c7cc31030c400300c0c0f030c30c73c31
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c3f030f30c3fc303c0c0cc30300c3c303ef030b003efcc083302ccc08f302303080303
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 9507757217
noncomputable def c1762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c400f10f0c73c313f0c70c31330c4f030000c03030030c7cc31
noncomputable def c1762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c023f008cc02f30083c02cc3340c020033700cd0c3370c02
noncomputable def c1762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1762tll c1762tlr
noncomputable def c1762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c230308f302fcc0800c2f0c08330200c0b030230c0b3302
noncomputable def c1762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ff0c3fc30300c3f030f00c0f0303000fb003e0c0f8c303
noncomputable def c1762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c1762trl c1762trr
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1762t⟩
theorem c1762tll_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tll.values = true := by
  decide +kernel
theorem c1762tlr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tlr.values = true := by
  decide +kernel
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1762tll c1762tlr (by decide +kernel) c1762tll_closed c1762tlr_closed
theorem c1762trl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762trl.values = true := by
  decide +kernel
theorem c1762trr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762trr.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c1762trl c1762trr (by decide +kernel) c1762trl_closed c1762trr_closed
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 9571757217
noncomputable def c1763tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2105000038e2c940000e38b25000371d000a000dc76105000371d000a0000e3800000032810000c620a060a38000180000000006000538000180928e00006000000dc8281
noncomputable def c1763tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842037320ca5080dcc8329420e6320c8b28398c8320164e6320c8b28318c8320164c6320ca108318c832000ae632488002806e9229420c6320ca108398c832
noncomputable def c1763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723044642) c1763tll c1763tlr
noncomputable def c1763trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2508006e62b016401b98ac000006e4170000c63105c000398c417842001b98ae108000353a9420000d4ea508006e832016437320ca108006e8322ca001ba0c8059000353a
noncomputable def c1763trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac63192c0028dcc64b8420373190e5080dcc6432ca0373190e508398c6432ca0e63190c059318c6439420c63190cb28318c6438420e63190c059398c643
noncomputable def c1763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269942171203) c1763trl c1763trr
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766666131506) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x370dcc7318c6300018000), (unpackWindows 8 3 5 0x164594250842102c9508280028000), c1763t⟩
theorem c1763tll_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tll.values = true := by
  decide +kernel
theorem c1763tlr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tlr.values = true := by
  decide +kernel
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723044642) c1763tll c1763tlr (by decide +kernel) c1763tll_closed c1763tlr_closed
theorem c1763trl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763trl.values = true := by
  decide +kernel
theorem c1763trr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763trr.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269942171203) c1763trl c1763trr (by decide +kernel) c1763trl_closed c1763trr_closed
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766666131506) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 9763757217
noncomputable def c1764tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000e0740000e0828100008920a068c380001800000000060005380001807ace00006000000003281
noncomputable def c1764tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bd638224f5946000381d000a38224f4b46000381d5bd6000e0758f5800381da3d6000e075746000381d
noncomputable def c1764tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753095686173) c1764tllll c1764tlllr
noncomputable def c1764tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x651889224f4b46224893d5d1889224f58f5a24893d2bd689224f56f5a24893da3d689224f68ca0e0893d016838224f5eba0e0893d5d1838224f58f58e0893da3d638224f4b460e0893d651838224f4002a24893d
noncomputable def c1764tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577744107837) c1764tlll c1764tllr
noncomputable def c1764tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d1e89217268c7a2485c92d1e8921724057a2485c95d1e38217259478e085c97ade89217268c78e085c9015e3821725eb78e085c95d1e000d705eba224893da32889224f4b4780035c1651e000d704b478e085c9
noncomputable def c1764tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5bd7044a888002c112a222bd7044a8897460070a22a3d601c2888b460070a22651801c28896f58070a22000a01c2888af58070a225d180000e38002800038ea3d60000e38b46000038e65180000e398f58070a22
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737216001481) c1764tlrl c1764tlrr
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24195139901) c1764tll c1764tlr
noncomputable def c1764trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1683821929eba0003642a328000d9099464912a222d19244a8897464912a220168000d9098f5c912a222bd7244a8896f5c912a226519044a88a8f5c112a222d19044a8897464112a22000b244a88a8f5c912a22
noncomputable def c1764trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa31f04490bc057c11242f7adf04490bd747807042fa31e01c10bcb47807042f651e01c10bc057807042f0001044905c0004912417a328892192a8ca0e0864a01688921929eba224864a000001c105deb7807042f
noncomputable def c1764trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111528011338) c1764trll c1764trlr
noncomputable def c1764trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7ae92449ece8ca41127b301692449ecc05a41127b37ae801c1ece8ca00707b37ae90449ecd947c91242f2d1f24490bd747c91242f7adf24490bd747c11242f651f04490bc057c91242fa31f24490bc05a00707b3
noncomputable def c1764trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x65192449f4cb4649127d35d192449f4d8f5c9127d32bd72449f4d6f5c9127d3a3d72449f4d94641127d32d190449f4d74641127d363d70449f4c002c1127d32bd70449f4d6f5c1127d3a3d70449f4c002c9127d3
noncomputable def c1764trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803079653299) c1764trrl c1764trrr
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775175611439) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715236579874) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1244a0890070449038200018000), (unpackWindows 18 3 5 0x28ca3d740168ca3d747968fa31ef5bc057b28c5d185a328f5b1eb5bd657ac0028000), c1764t⟩
theorem c1764tllll_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tllll.values = true := by
  decide +kernel
theorem c1764tlllr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tlllr.values = true := by
  decide +kernel
theorem c1764tlll_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753095686173) c1764tllll c1764tlllr (by decide +kernel) c1764tllll_closed c1764tlllr_closed
theorem c1764tllr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tllr.values = true := by
  decide +kernel
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577744107837) c1764tlll c1764tllr (by decide +kernel) c1764tlll_closed c1764tllr_closed
theorem c1764tlrl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tlrl.values = true := by
  decide +kernel
theorem c1764tlrr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tlrr.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737216001481) c1764tlrl c1764tlrr (by decide +kernel) c1764tlrl_closed c1764tlrr_closed
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24195139901) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trll_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trll.values = true := by
  decide +kernel
theorem c1764trlr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trlr.values = true := by
  decide +kernel
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111528011338) c1764trll c1764trlr (by decide +kernel) c1764trll_closed c1764trlr_closed
theorem c1764trrl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trrl.values = true := by
  decide +kernel
theorem c1764trrr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trrr.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803079653299) c1764trrl c1764trrr (by decide +kernel) c1764trrl_closed c1764trrr_closed
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775175611439) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715236579874) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 9827757217
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c313f0c4cc31f30c43c313c0c00c31000c03030cc0c30c31
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333023cc0830cdcc3343302c0334c0cd003c700f100337c0cd
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00ccf003e300fbc03ecc308f0c23030bc0c20c30bf0c2
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3c030fc0c3cc30fcccccf33330ccfc3330cccff333
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 9891757217
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c4cc31fc0c730313c0c40c31f00c70031300c4f030000c03030000c43031
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xb00020c33400cdc033730cd0c03400f1c03c4fc310f0c73c31ff0c7300d
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f80333f030bf3023030b003eccc0bf0020cc0b3002f000830023c008f302
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3c030ff003cf00fc0c3c000fc003c30f330ccfc333cc3ccc00f
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 10083757217
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1679dbedb7d82f209b6df6db001679000037d8016791bedb7d8000b91becc7a8000b9dbecc7a80000000000180000a9000001802f209000001802f20900df6db0
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xb30006fb650179000003b25017901bedbb2501790dbedbb25000001becc51500000dbecc51500000b31472810000000ecc2810000063ecc2810000500003b25
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1790dbecc4be0000500076e3200005b31f6e32017901becc4be000050000048e017900000048e000b37db6fb650000500ed59f100005b6ed59f1000057d98ac9e
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5b6df664f000bc00076ac3000bc7db76ac30000500df664f000007d98a3830000000076617000b37db76cd6000bc0000385a000bc7d98f85a00000b31f6617
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 768799632598) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23582014309) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xdbedb1bedb7db76b6df6b31f600df6000767db6f7d98f0006fdbecc1becc7d98a0000300000), (unpackWindows 5 4 5 0xbc000b3017900000500000), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 768799632598) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 3) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23582014309) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 9123917217
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cdc03c7000dff0c73c313f0c400f1f30c70c31330c70031000c0f030030c43c31
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c3fc30f00c3cc0c3f030f030f3000ff3020c0fb33020c00833023cc0bc003
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 9187917217
noncomputable def c1769tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c70c31330c7cc31000c70031000c030303c0c00c31
noncomputable def c1769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000830cdcc3340002c03c400cd3f0c7fc31003c700cd
noncomputable def c1769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c1769tll c1769tlr
noncomputable def c1769trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000f003e0c0f80003fcc0800c20cc0b33023cc0b00c2
noncomputable def c1769trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3c030fc0c3cc30f3030fc0c3c0c0cc303f0c0c000f
noncomputable def c1769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1769trl c1769trr
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1769t⟩
theorem c1769tll_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tll.values = true := by
  decide +kernel
theorem c1769tlr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tlr.values = true := by
  decide +kernel
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c1769tll c1769tlr (by decide +kernel) c1769tll_closed c1769tlr_closed
theorem c1769trl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769trl.values = true := by
  decide +kernel
theorem c1769trr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769trr.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1769trl c1769trr (by decide +kernel) c1769trl_closed c1769trr_closed
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 9379917217
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303c30f3c33cfb0033008f0230f8303
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 9763917217
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03430cdff0c73c313f0c400f1030c4f031fc0c43031000c0f030cc0c43c31
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c3fc30ff003fc0f33003c030ff00cff3020c0f833023c00bf0023cc08c0f3
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 9827917217
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc337fc31003c430cd0f0c73c31000c0f030030c4fc31
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ff03cc030f30c3f303e3cc0bf3020c0f8c0f3
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 10147917217
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4c31f0c4f31f3c3ff000c3c30fcc0031
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f02f334fcd3037c0d3337fcd
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cf333ff08c3e330bcc23f08f3e
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cff03c30f003f00f303f30f
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 8996237237
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc3e3cf8c023334fcd3c08031ffc000cfcc0030f0c0330f3c00f1
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 8996237257
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8030f0c33433020c3080c3100cc40c0c000c0f03000c3000f1
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 8996237277
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf83023f340023008f02
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 8996237337
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3008ccd3f34f0200c7ff00033f3000c3c30f3c00f1
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 8996237357
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3008ccd3f34f0200c7ff00033f3000c3c30f3c00f1
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 8996237377
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc3e3cf8c023f340023c080f10030031f3c0030f0c3f30ffc0ccd
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
