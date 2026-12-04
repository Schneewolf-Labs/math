import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1715M : Machine 4 := unpackMachine4 12353919297
noncomputable def c1715tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27799e613009d8e7984cdb7639e6130003800371400000000600edd8000180db7600006036dd800384c
noncomputable def c1715tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb7639db3436ddd2d984c027639db3436ddced984c02776a661336ddda9984c02773b6613009dd2d984c
noncomputable def c1715tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770417649740) c1715tllll c1715tlllr
noncomputable def c1715tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4eda000e7b4000000328101da000e7b76ddced4cd802776ccf3636dddb33cd8db774b5336009dd333cd802773ccf3636ddcf33cd8027601cf3636dde676cd002776a5b3436ddda96cd0db7601cf3636ddd333cd8
noncomputable def c1715tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42386025680) c1715tlll c1715tllr
noncomputable def c1715tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6edb6a667b5bb6e6799ed4edb6a667b4004e6799ed001239e67b53b68e799ed6eda39e67b53b6e6799ed
noncomputable def c1715tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6eda00036a8000006538201da00036a93b6d2d99ed4edb3b667b5bb6ced99ed00134b667b5bb6d2d99ed
noncomputable def c1715tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290639853) c1715tlrll c1715tlrlr
noncomputable def c1715tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4edb6a5b6a93b6e676daa6edb99db6a93b68e76daa4edb4b536a9bb6d2d4daa6eda39db6a93b6ced4daa4edb6ccf6a9bb6db33daa4edb4ccf6a9bb68073daa4edb3ccf6a9bb6cf33daa6edb4ccf6a9bb6ced4daa
noncomputable def c1715tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354660003242) c1715tlrl c1715tlrr
noncomputable def c1715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904415357421) c1715tll c1715tlr
noncomputable def c1715trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13b5120c004ced4dda00134b53768004d333dda001239db748004e676dd200133ccf768004db33dda
noncomputable def c1715trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14b52c9c0005b33b2700013b52c9c0000e76a1f00016a5920c077000050f6ee0000143c0004f33b27
noncomputable def c1715trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107439235) c1715trlll c1715trllr
noncomputable def c1715trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdb7639a9b0f6dd800a6c3027639a9b0f6ddd2d4b37db773b52cdc09dd2d4b37000e0029aef6dddb33b37db774ccecdc09ddb33b37db773ccecdc09d8073b37db7601cecdc09dcf33b3702774ccecdc09dced4b37
noncomputable def c1715trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939998007) c1715trll c1715trlr
noncomputable def c1715trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ee001cd59c09dd2ca6c3db774b29b0c09dceca6c3db7799a9b0c09dda8a6c3db776a29b0f6ddceca6c3
noncomputable def c1715trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ee13b5159dbb85b335674ee13b5159dbb853335674ee13ccd59dbb84f335674ee14ccd59d3b85b33567
noncomputable def c1715trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904818468199) c1715trrll c1715trrlr
noncomputable def c1715trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6edb6a5a9bc004da96a6f4edb6a5a9bd3b6e676a6f6eda39da9bc004e676a6f6edb99da9bc0048e76a6f4ee16a5959dbb85a965674ee199d959dbb852d45674ee039d959dbb80e765676ee199d959d3b68e76a6f
noncomputable def c1715trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1355149034855) c1715trrl c1715trrr
noncomputable def c1715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42385974979) c1715trl c1715trr
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904510332330) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa5b33b66d4ce6791cf36a5b33b0e76a5a93b52d99d3339e6601cc0018000), (unpackWindows 8 3 5 0xdb7604edbb6a76d01da00240038000), c1715t⟩
theorem c1715tllll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tllll.values = true := by
  decide +kernel
theorem c1715tlllr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlllr.values = true := by
  decide +kernel
theorem c1715tlll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770417649740) c1715tllll c1715tlllr (by decide +kernel) c1715tllll_closed c1715tlllr_closed
theorem c1715tllr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tllr.values = true := by
  decide +kernel
theorem c1715tll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42386025680) c1715tlll c1715tllr (by decide +kernel) c1715tlll_closed c1715tllr_closed
theorem c1715tlrll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlrll.values = true := by
  decide +kernel
theorem c1715tlrlr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlrlr.values = true := by
  decide +kernel
theorem c1715tlrl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290639853) c1715tlrll c1715tlrlr (by decide +kernel) c1715tlrll_closed c1715tlrlr_closed
theorem c1715tlrr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlrr.values = true := by
  decide +kernel
theorem c1715tlr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354660003242) c1715tlrl c1715tlrr (by decide +kernel) c1715tlrl_closed c1715tlrr_closed
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904415357421) c1715tll c1715tlr (by decide +kernel) c1715tll_closed c1715tlr_closed
theorem c1715trlll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trlll.values = true := by
  decide +kernel
theorem c1715trllr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trllr.values = true := by
  decide +kernel
theorem c1715trll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107439235) c1715trlll c1715trllr (by decide +kernel) c1715trlll_closed c1715trllr_closed
theorem c1715trlr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trlr.values = true := by
  decide +kernel
theorem c1715trl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939998007) c1715trll c1715trlr (by decide +kernel) c1715trll_closed c1715trlr_closed
theorem c1715trrll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trrll.values = true := by
  decide +kernel
theorem c1715trrlr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trrlr.values = true := by
  decide +kernel
theorem c1715trrl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904818468199) c1715trrll c1715trrlr (by decide +kernel) c1715trrll_closed c1715trrlr_closed
theorem c1715trrr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trrr.values = true := by
  decide +kernel
theorem c1715trr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1355149034855) c1715trrl c1715trrr (by decide +kernel) c1715trrl_closed c1715trrr_closed
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42385974979) c1715trl c1715trr (by decide +kernel) c1715trl_closed c1715trr_closed
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904510332330) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 12545767297
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc4ccc00c00f00330fcc
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f30ccf33003c30f
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 12609775297
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc803330cc0f100c000c33300cd
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 12609799297
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00ccc33003c0cd00c0ccc03c43f2
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 12609815297
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc8c33c03c0f100c033033300cd
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 12609831297
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33cf330fc8c33c03c3cd03c40cd333003033c0ff03f30332
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 12609839297
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f30cc333c03c0cd00c0ccc03c43f2
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 12609879297
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33003f00f03f43f200c0ccc03c4033
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 12609895297
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc333ccf30f03f40f10fc4ccc00c03f03f303f2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 12609903297
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f30ccf33cc3c3f103f4fcc00c0ccc03c43f2
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 12609911297
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c3303c403033300fd
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 12609919297
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cf330fcf30f0fc83f103f4fcc00c0ccc03c4c33
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 12692967297
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0338c33c03c0f100c033033303f2
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 12724967297
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc333ccf30f0fc80f10fc4ccc00c03f03f300fe
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 12728167297
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f30ccf33cc3c3f10fc8fcc00c0ccc03c40fe
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 14145775297
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc8003cfcb0cd0fc8ff2c3c7ccc03c400c00c0c3033300cd
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 14209775297
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c70f13030ccc00c0c300033ccc
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8003c00f3f203cb0f20fc8ff2
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 14273775297
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2000f3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 14465775297
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1fc33000f1c03c430cccc3333030000c30030c0030f0cc
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f3cfcbf3f20000fc3f20cfcb03f2f033403f230fcb33f2
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14913775297
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff200cc3f23337ccd30cb3f2
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 15105775297
noncomputable def c1735tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33300cc00033000ccc03300f00c3c33030000c03030003c330f0
noncomputable def c1735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc400cd00fc703f130fc7f3cc003c733cccc33033cc3cf3300f1
noncomputable def c1735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1735tll c1735tlr
noncomputable def c1735trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcb0ff2c0fc8c3f2f0fc8c3cdf0f3403cd30337c0cdc0f3403f2
noncomputable def c1735trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcc033000fcc03f3ffcbfff2f3fc83ff2cffc80033
noncomputable def c1735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1735trl c1735trr
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1735t⟩
theorem c1735tll_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tll.values = true := by
  decide +kernel
theorem c1735tlr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tlr.values = true := by
  decide +kernel
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1735tll c1735tlr (by decide +kernel) c1735tll_closed c1735tlr_closed
theorem c1735trl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trl.values = true := by
  decide +kernel
theorem c1735trr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trr.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1735trl c1735trr (by decide +kernel) c1735trl_closed c1735trr_closed
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 15169775297
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc8033cfcb0cd0fc8ff2c3c7ccc03c400c00c0c3033300cd
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 14145783297
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f2c3340f2c3cb3f2
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 14273783297
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 14465783297
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ff3f23fcbff203cb0f2c334ccdf3343f2
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 14913783297
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff203cb0f23337ccd30c83f2
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 15105783297
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cd00c40f1c3c4c0c3330cf000c0c30f3c3ccc
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03fcfc8ff2ffc80f2c3c8fcd0f373cdff343f2
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 14084991297
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b03f3fc83f2cfcbff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 14091391297
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc800ecfc80320fc8ff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 14100991297
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c430cc0f33000f103cc0cf30000c0c030cc0c333f0
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00f3b03ce300fc03f20f3c4c0cd33f37000e
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 14107391297
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2003b3f2c0c83f23fcb0cdc3c40cdf33003030c0ccc03c4032
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 14116991297
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03f3fc83f2cfcbff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 14120191297
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f13037ccc00c0c303330c31
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00f80fec3f8ff2c0c83f2cfcbff2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 14123391297
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334ccc00c0c30f0c3ccc
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc803ec0fb3f2f334c320fc8ff2
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 14132991297
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d6954612c85c1d234b5d16990d6950002c85c75a54000b2170d6954612c85c0000174590c0000070000d2140000000000c00748d000003005487400000c0000074590d214
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d69500b5d12135a5612d7448400000000c5010000116431404d69500b5d12169521184b5de001d24612d7785487574613da1a5480002d77800748000b5de1521d2d745a84
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128150501085032) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x749e00000b0e00000b5d164780000003147020000190c51c09521e00000b0e0001e12d74525a5480000de7500748000378d401d24613de350001c02d74525a5484613de75
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1235a84b5d54721d6a12d7551da5485d185d2f48d6802d7551c875a00b5d547007480000343c01d25d164d0f1d27974612cf9235a2d74615621d68b5d18559a54800001d2f
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 371765341080382) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 517412641689889) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x5d185745984b5c02d72d745184b0002d16430000c0000), (unpackWindows 10 3 6 0x54874875a48d69d69535a5401d21d235a5480001c0000), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128150501085032) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 371765341080382) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 517412641689889) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 14136191297
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03f3fc83f2cfcbff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 14081799297
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3fc83f2cfcbff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 14081815297
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3333cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc03f2300fcc33f03334c3cd003c40cf130334cfcd
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 14101023297
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc73ff00c3303ccccc3c33cf0000c3303000cc333f0
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0cce300fcc33f30f34cfcd003c40cf13033403f2
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 14139423297
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331cffc030cc0f3333cf0000c33030cc3c333f0
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f033f8c03f30cfccfcd003c4c0cd30f3403f2
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 14085031297
noncomputable def c1755tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe38c5d7000a00718c83bb401c6321aed00718c8000e000dc50ee580034440000000060168580001803b960000601ae58003444
noncomputable def c1755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9601c64d40770003c2d000e01c64d4ee5807193572da000e38000000032813b5a38c5d71ad68e3175c01da000e381cb40003c2d
noncomputable def c1755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31824484188) c1755tll c1755tlr
noncomputable def c1755trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b5c38cb4b8ee580786a26b9601e1a880770e32d2e00000194e08000463738201dc38c6fa4ed70e31be96b5c38c6fa40000e32a1e
noncomputable def c1755trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b5c01c571c077000058f01dc01c571ced700715c76b5b18ddae800380786ba000f18ddae8076c6376ba3b5b18ddae9cb4000058f
noncomputable def c1755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844434906414) c1755trl c1755trr
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883793) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xd6b8ed700ee6b5a76b4076b5cb3b96e5a00038000), c1755t⟩
theorem c1755tll_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tll.values = true := by
  decide +kernel
theorem c1755tlr_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tlr.values = true := by
  decide +kernel
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31824484188) c1755tll c1755tlr (by decide +kernel) c1755tll_closed c1755tlr_closed
theorem c1755trl_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755trl.values = true := by
  decide +kernel
theorem c1755trr_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755trr.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844434906414) c1755trl c1755trr (by decide +kernel) c1755trl_closed c1755trr_closed
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883793) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 14091431297
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0e300fc33cd0ccc803f20c33000f1000c330303c3c0c0cd
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 14101031297
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc0f3333ff0ccfc0f3f03ffc33f303c3c00c30000c33030cf0c0fcf0
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330fccf3f00fc80f0e300fc3fcd0ccc833cd30334cccd33f343f32
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 14107431297
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c430cc0f3333ff03cfc03ff03ffc033f00f3c0fcf00c3c00030cc0c03f303c3c333f0
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f03c38c03f0fcc8333203cc803f2030c8cfcd0ff3433cd0333403cd03f340332
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 14117031297
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f00fc80f3e0ccc833cd03f340f32003c43ff00c330f0f0000c330300cfc0c0cd
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 14120231297
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffe300fc03f20cf34333203cf800f10cfc4f0f0000c330300c330c0cd
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 14123431297
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cdfcf37c0cd003c4c0cd0cf3430cc3c330f0f0000c33030fc3c3f0cc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f0fcf8ff3effcf8f3f2fcfc803f23cccbf3320cfc80f3e
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 14136231297
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc003c73ff03ffc030cc3f3c333f0000c330303c3c0f3f0
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc03f203cf8c03f0ff3433323033433cd33f343f32
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 14273839297
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3033c0ff03ffcb0030fcb3f23fc8303
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 14465839297
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc0f3333ff0cf3c333f0030333330cfcc00c30000c33030cf0c330f0
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f03c0c3f03330fc03f200c0cc3cd30334cccd33f343303
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 14913839297
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdc3c40cd3f33fcc03c70cd
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccff2ffcb033f3c83f2ff34c3233cb3f2
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f3ccff33c0ff33f
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 15105839297
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x69a3281053319ae3a000000032813b92b8cd760ee4ae3ab343b9238cd76014c80038e80000bd36870003e9a371400003d36870000474d18000000000600ee48000180000e000dc50ee48e3ab34
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1c9b4d719eb0000b8e9b4dc9b00719eb000f35e9aec00a4d7acb7000e01e9aec0000e3a6d301dd1d3523c000346538201dc000123c00a4d71d6501dd19af49400a0071d6500000194e0800a007acb7
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943834917) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2e3a1c7535e803d2e331c6735c4038c74d8cd7a68c0018000), (unpackWindows 5 3 5 0x1401dc77240038000), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943834917) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 15169839297
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c430cc0f33000f1cf3c333f0000c33030cc3c33ff0
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc3f33300fcc33f00fc8033303334c3cd33f343333
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 14145855297
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffcb003cfcb0fd0fc8ff2c3c7ccc03c4c0c00c0c3033300fd
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 14273855297
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2c00f3f200c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 14465855297
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c4c0c00c0c30f0c3c0c
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f2c3f4cfdf3f73f2
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 14913855297
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c0cc3f233f7cfd30cb3f2
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 15105855297
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f1f3c0c0c00c0c3033c0ccc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb033fff43f20ff73fd3ff73f2
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 14088263297
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f40f1c3c403df330c3100c0c303333c31
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0ce333bcce3fcbff2c3f43f2cfc80ce
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 14091463297
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7ccc00c0c303333c31
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc038ccef338ff200c83f2cfcbff2
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 14094663297
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c7ccc00c0c303333c31
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2c3f43f2cfcbff2
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 14107463297
noncomputable def c1776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf03fcc330f00fcc333303ccc33f303f0c03c30cf0c33030000c030303c0c03330
noncomputable def c1776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f1ffcc7f3313fcc400f1ff0c7f0313f0c43ccccffc030cc3c0c4f331
noncomputable def c1776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1776tlll c1776tllr
noncomputable def c1776tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333dff0f4333dcf0f7f03d0f0f4fc3dcc0f7fff10c0f7f3f1ff3c4f3f13ffc4f03d
noncomputable def c1776tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f43cfdfc3f730fd3c3f40cfd303f7ff3d003f73f3dfccf43f3d3fcf430fd
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1776tlrl c1776tlrr
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1776tll c1776tlr
noncomputable def c1776trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c32cc0c80c32000c8fffdffff4303233ff4f3fdfcff4c3fd3f3f7fcfdccff73ffd
noncomputable def c1776trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff038030ecf038cc0e0f038fc0efc03b300e3c038c00e00fc8000e0c0380c0e
noncomputable def c1776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1776trll c1776trlr
noncomputable def c1776trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cce3c33bf0ce0c338ff0effc3b30ce0fc380f0e33c38f30e0cc3b330efcc3b3f0e
noncomputable def c1776trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f300fcffcefff38cc3f0ff38f3cefcf3833ce3f33bfcceccf3b3fce
noncomputable def c1776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1776trrl c1776trrr
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1776t⟩
theorem c1776tlll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlll.values = true := by
  decide +kernel
theorem c1776tllr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tllr.values = true := by
  decide +kernel
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1776tlll c1776tllr (by decide +kernel) c1776tlll_closed c1776tllr_closed
theorem c1776tlrl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlrl.values = true := by
  decide +kernel
theorem c1776tlrr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlrr.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1776tlrl c1776tlrr (by decide +kernel) c1776tlrl_closed c1776tlrr_closed
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trll.values = true := by
  decide +kernel
theorem c1776trlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trlr.values = true := by
  decide +kernel
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1776trll c1776trlr (by decide +kernel) c1776trll_closed c1776trlr_closed
theorem c1776trrl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trrl.values = true := by
  decide +kernel
theorem c1776trrr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trrr.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1776trrl c1776trrr (by decide +kernel) c1776trrl_closed c1776trrr_closed
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 14110663297
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdf0f70f130f40fdf0c4cccf330cf000c0c30f3c00f1
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cffccec0ff33fffcb3f23fcbffdcff4ffd0fc8cce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 14120263297
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f7ccc00c0c303333c31
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8ff2c3f43f2cfcbff2
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 14123463297
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d3333ccc00c0c30f0c3c31
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0ffff2f0f8cfe0fcb3f233f7cfdf0c8ff2
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 14126663297
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d3333ccc00c0c30f0c3c31
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fb03fcfc8ff233f7cfd0fcbff2
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 14136263297
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c3103c4ccc00c0c30f3330f1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0fcff2ffc8cfefff43f20ff73fd3ff73f2
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 14142663297
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fdf333c3100c0c3033300f1
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33fbcfecfc8ff2ffcb03f
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 14085071297
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40fd03c70f133c70cc3330c3000c30300333ccc
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff3ce3f3bfceffc8c0e0fcb3f23fc83ce
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 14091471297
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc8c0ecfcb0320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 14104271297
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00f703d30f7ccc03c7c3000c0c3033330f1
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0fcff2ffc8c0ef0c83f233f7cfd30cb3f2
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 14107471297
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0fc00ec038c0ecfc8ff230cbc320fcbff2
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 14110671297
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303803f3fc83f2cfcbff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 14117071297
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c30f0c3ccc
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ef0f8ff2f3f43f2cfcbff2
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 14120271297
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c7c3d3333ccc00c0c30f0c3c31
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0fcc3ef0f8cfecfc8ff2f3f7c320fcbff2
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 14123471297
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c30f0c3ccc
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8c3ef0fb3f2f3f7c320fc8ff2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 14133071297
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ccc03c70cc00c0c300330ccc
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3e00fcff2c3f43f2cfcbff2
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 14136271297
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb03f3fc83f2cfcbff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 14139471297
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fbff2cfc8ff230fb0fdc3c40fdf33003030c0ccc03c43f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 14081879297
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c30f0c3ccc
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fcff2f3f43f2cfcbff2
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 14081895297
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec480735b8000eb88d85000380735b0000f35cd6c00004d7118000000000600ec480001804b9200006000038003614
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e232814b9239add312e4ae6b74c0000000ca04ec4ae6b7443b1335cd6e12e4cd735b83b1239add112e4800374c
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298288555448) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18972e6b9a5625c39ae695c970e6b9a501d8b9ae695c9700039a50000b9ae27407600039a5625c000e6940760e6b9a5
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c974d734af625c01cd2bdc9700734af625d35cd2bdc97000048f00000194e08000446538201d8000123c0764d7148f
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964727777701) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15120541) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae601ce6b8ae6b1cd6b88c0018000), (unpackWindows 7 3 5 0xe4b989700ec4b9276240038000), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298288555448) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964727777701) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15120541) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 14088303297
noncomputable def c1796tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeea800396c01da3dc5d90ed68f717646b5a3dc5d90003800371400000000600ee48000180ac9200006000038f71764
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aea807b5c96bb801ee2b4003807b5b93baa01ed72400b007b8ad0000000ca040770003da57564000f694eee007b8ad
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849654524268) c1796tll c1796tlr
noncomputable def c1796trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed6ee396ba00003daec78003ee396ba01dbb8e5ae8000006538201dc3dc73c4ed70f71cf16b5c3dc73c40006e39382
noncomputable def c1796trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5c01eeb1c077007bac73b5c01eeb1c077000048f01dc3daf958ed70f6be566b5c3daf959d59000048f
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844401379002) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16194777) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63dc40018000), (unpackWindows 11 3 5 0xd754eeabab26b5c76b807735ad3b5a03b40038000), c1796t⟩
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tll.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlr.values = true := by
  decide +kernel
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849654524268) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trl.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trr.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844401379002) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16194777) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 14094703297
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc03f203f38c03f003c433f1000c330300c330c0fd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 14101103297
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc0f33333f0000c3303003cc33ff0
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfc0fce300fccffd0cfc43ff1303f403f2
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
