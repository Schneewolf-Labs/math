import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c889M : Machine 4 := unpackMachine4 4085499217
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc333f00ffc330f0000c000f00c3c033f0
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f34c3cd03f3403c10fc073f010030403cd
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f80c3e330f8cff200cc80f3230fc8c03e
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c33c333ff83f030c30c3fc3
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 5365499217
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e4438241d00000e09944000038200000190e080002ef220100000000600003800bbb80000000c804000017791d
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba2002d97c003aef2713745800028be2ca000040301dc05de328e838000403a20e000100c0038003713
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820686) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1775de4002c0018000), (unpackWindows 10 3 5 0x22ca1dd101dce8b194420e8a20e741c0038000), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820686) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 9205499217
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0043c0103c0433f0000c000f00c3c03ff0
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc80c3200cc803cd30034c30d33c340fcd
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303303f8c3fe33ff8c03e30fc8cff2000f8cc3e
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3f300f0c30c33c30ff0f3c0f
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0x3300), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 10485499217
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc8c03e00cc8c0f2333c800c100f343cf0000c030f003c040c32
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33f3ccfcf03f330fcfc3c30c30f30c330330cf8cf3e0fc0f300f
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 11765499217
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f043f01cffc00f01cfc0433f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f233fc8cf3230cc80f32303c80c32330c8cfcd30f340fcd300c80332
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03cfc0c33030f00f3c03ccc0ccffe0c00cc0fe030f8cc3e30ffb3003
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3ccf0fcf03cc30fcc33f3fc33003f33c3cc30c33c30ff0f300f
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 15605499217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1f89d34b4003d350c3163d70c4e8940004d3781d63d60002894ec78014d2d00009bc080400000032010001898c8040038009bb0000000006000004313180000f89a6ec0000013781d
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1e002577cec7e2695df000f898d84c0764d377c2000e000d84c003a6f06130001a862678076000048e01d90c4d2380004c6438201d93a6a0f4000006438200017810e0807601377c2
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31678113853) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x13a6814d6a189a6e04df13a001486274d4137862690013898c0018000), (unpackWindows 4 3 5 0x3b1e03b00038000), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31678113853) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 18165499217
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e4438241d00000e09b54000038200000190e080002ef220100000000600003800bbb80000000c804000017791d
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba2002db7c003aef2713745a0002abe2da800040301dc05de328e838000403aa0e000100c0038003713
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820686) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1775de4002c0018000), (unpackWindows 10 3 5 0x22da9dd101dce8b5b5420e8aa0e741c0038000), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820686) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 22005499217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33233f340c3230f3403c100f340fcd0fc043ff003c0430f0000c000f00cfc000c1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffcc3ff33ff0cf0c3f030c30c3fc330ff8cc3e303f8c03e30fc8cff2030f8cffe
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0x3300), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 23285499217
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200f340fcd030c80f01000c030f00ffc000c1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff0c30f30ffccffccffe33fc8c03e30ff83f03
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 24565499217
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc80fcd030c8033203c0400c1000c030f00ffc003cd
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfffcc3ffccffccfff0c30c3fc330ff8cffe0fc0f30ff
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 245507217
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f03ec3fb3fe03043cd00c0cf03fc0332
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 2805515217
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c1c0340c1c3043c13fc3ff000c0cf0f3c3001
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb332ff370320f373cd3f34c32
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc03f00c303c0fb0fec3c83f2cfcb3fe
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f30f3c3ff0fff0cc0f330fcc33f0c30f
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 4085515217
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03070c10f34ff000c0cf0f3c3ff0
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fcc80f2c3cb332ff370320cc8f32
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cc0cf03fc0cc03c0fb0fecff8303
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c3ff0f333c30f3f0ffc3303f30f
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 5365515217
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f230cc803f200cc80032300cb0332c0f3700c100f3730f0000c030f000304c3cd
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfcc30f3f030c30cc00f33c0c0f03c3c0c3003300fb0003cc00c3f03
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 9205515217
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c30cf300f80c0303c0c03cd00cc800c1000c030f000c3403f2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 10485515217
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83cd0cc80f23fc00c100c00f033c03c1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0fcff83030cfb33ec3f8cc3
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 11765515217
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff370c10f373cd3fc3ff000c0cf0f3c00c1
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303eccfb0f20fcb3f23ccbf32c0c8332ccc80f2
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f3033c0ff03300fc03cff8003c00c303
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f30f3c3ff0f303fc0fff0c00fc03c30f
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 18165515217
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370c10f373cd3fc3ff000c0cf0f3c00c1
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb0f20fcb3f23ccbf32c0c8332ccc80f2
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ff03330fcc30c0f303cff8c03f00cf03
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 22005515217
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f3433203c80c100c0cf03fc00cd
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fccc3c3fb3fe0c0cfc3
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 23285515217
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83cd0cc80f23fc00c100c0cf00fc03c1
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfc330fccffcff830303fb0fe0ff8cc3
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 24565515217
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f80fe0cc80f20fc80c10f043f000c0cf03fc03cd
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff330c3c30ffb3fe0c0cfc3
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 245531237
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3300c1c30700c00c0cf0f3c0ccc
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fccb03e330f3323ff7ffd0cc8f32
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 245531257
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fdc0f40c1c3040fdf330c0c3330cf000c0c30f3c3001
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300ff32c0fbc03cccbc320ccb0323ff7ffd30c8f32
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 245531277
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0f80c100c0cf033303fd
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 245531337
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c332c0fb33e33300c100c0cf00c303fd
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 245531357
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff4332c0f80c100c0cf0333033d
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 245531377
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04fcc0304ff000c00f033c0ccc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3fe330f33e0ccb03e0cfb0fe
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 245531437
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c332c0f8ffdf3f43fdfff40c133f3cfcf3c0030f0c0cf0f0f0cfd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 245531457
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc130f4cfcf3f3c01f3c3c3c00c3c3033c00fc
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f03e30fbc3e3ff7ffd33f7cfd0ff4332
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 245531477
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb03ef0f80c100c0cf033f03fd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 245531537
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3fe330f03e0ff4332c3f80c10ff0ffc3fc003033c03f033f03c1
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 245531557
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0f80c100c0cf033f03fd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 245531577
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3fe330f0fe0ccb03e0ff83c13ff00c13fc003033c03f033f03fd
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 245539237
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0307cccf0070c1c33300c0333cf000c0cf00030ccc
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc3efccb03ef0f8332ccc8ffd0ff73fdfff4f32
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 245539257
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc01f004ccc03330ccf333cf03fc30f000c00f033c3ff0
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f7c3d3f07fc100f7cc10f070c1fc040c133073c1
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3200fb332fff43323cc83fdcff4cfdccf7f3df3f4ffd
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3cff8cc3f30cf3efcf833e30fbc3eccfb0fe
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 245539277
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1f0f7c013333ccc0304ff0ffc0cf000c00f0f3c00cc
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f0fe30fbc3ecff833200f8ffdf3f43fdfff703e
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 245539337
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307c01fc04cccfc300ccf33030c3033c0cf3c00300cc0cf00030f0c
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc33cfbf3ef0fb03e30fb33efff43fd3ff4cfdf0f7f3df3f4332
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 245539377
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff00333cf000c00f033c0ff0
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7fc1f0f7cc1f007f0103043c1
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c926tll c926tlr
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3fe330ff3eccf8f3ec3fbc3ec0f8c3efff7cfd0ff4ffd0cc833e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 245539437
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0103040fc33f3cfcf3c0c3c00c3c3033c3c3c
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f03e30fbc3e3ff7ffd33f7cfd0ff4332
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 245539457
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c010304c3d03f0cfc00c0cf0f3c3cfc
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f8c3ef0fbffdf3f43fd3ff4332
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 245539477
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c0103040fc00c0cf0f3c0cfc
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f8c3ef0fbffdf3f43fd3ff4332
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 245539537
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0040c13ff3cfc0ff3ffc03f0ff0ffc3cf000c0cf00fc0cfc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3f8c3ef0fb3fe0cc8ffdfff7cfdf0f4cfd0ff703e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 245539557
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c3df3f3c010307ff003f3cf000c0cf03fc0cfc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3f0fb0fecff8332c0f8ffdf3f43fdfff4c3e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 245547237
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe330c3fd0ccb03e03303cc00c0cf000300c1
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 245547257
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff403d03070c103f4fcc0f333cc033003033c3cf0c333fcc
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3f3f8c3e33f8c03fccb3323cc8c32fff70320ccb03e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 245547277
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10ff4ff000c0cf00fc03cc
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cffe330c3fe03fb0fe33fb3fe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 245547337
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0cffe330ccfeccfb0fecff833203043fd3fc00300cc0cf00f3303e
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 245547377
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3cffb0fe33f8ffe0cc80c10ff4ff000c0cf00f3303e
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 245547437
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fc3e33fbcfefff4332f3f43fd3ff703e
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 245547457
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff7c3d03070c133f4ffc0ff33fc33f003033c3cf0f3f3ffc
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3f3fbc3e33f8c03fccb3323ccbc32fff70320ccb03e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 245547477
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb03e33f80c100c0cf00ff03fd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 245547537
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0cffe330ccfec0fb0fecff83fd03043c13fc003033c03f00ff0332
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 245547557
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33ff8cc333fb03ec3fb3fe0ff40c10f04ff000c0cf00ff0332
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 245547597
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10ff4ff000c0cf00fc03fc
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33ff8cc30f0c3fe03fb0fe33fb3fe
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 2805555217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd03070c100c0cf0f3c303d
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccffccb03e0ccb3323cc8c03
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 4085555217
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e330c3fd00c0cf00304332
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 5365555217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30f00fc0f8003ccc8f32fcc8c03
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 9205555217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccb03e330c33d00c0cf003043fd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 10485555217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10ff4ff000c00f033c00c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333f3fe0cfb33ec3f8cc3
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 11765555217
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbf32c3cb33200cb0320cc8f32
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3f30fc03000f003300cf03
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30f303fc0f0c3cf0f
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 15605555217
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c83fdcff4ffd03070c100c0cf0f3c3c3d
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccc3f30ccffc0f8c03ccc8f32fccbc03
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 18165555217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320ccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcc3f0fccff300fc033ccbf32c0f8cc3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 22005555217
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff03e330c3fd00c0cf00304332
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 23285555217
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333ff3fec3f83fe330c3320f043fd3fc003033c03f0030703e
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 24565555217
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0f043fd0cc8ff000c0cf00fc00c1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0ccff0ffccc3c3f83fecff83c3
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 245571217
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f0fe0ccb03ecff80c10f043f000c0cf03fc03fd
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 245579217
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c0fb0fecff83c10ff4ff000c0cf00304332
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 2805587217
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fdf00f4c0fdf03f7c001000c030f0cc3c000c1
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c803323c3c8f032f0ff4c032f00cbf032
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ecffc8fff2fffc80ff2ccfc8f3f2fcfc83ff2
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3cf0cffc00c30c3fc03ff0cf
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 4085587217
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f0fecff8fc30fc83fd0cc8ff000c0cf0030703e
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 5365587217
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fd00ff703fd30ff400c1000c030f0cc3c300c1
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c332300c80332c0ccbc332
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00c00030c00ffff20ffcb3ff23ffc8c03e
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cfcc30f000f3033c33cf
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 9205587217
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd0cc80f2030403d00c0cf03fc033d
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccc3ccfb0fecff8fc3
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 10485587217
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f043fd0cc8ff000c00f033c00c1
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333f3fe0cfb33ec3f8cc3
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 11765587217
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc80ffd00cc80f320ffc000c1000c030f00cfc003fd
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3fc303c3c33cf0300c30c3303f8c3fe33ff833c3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 18165587217
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc83ff2300cbc03200cc803fd30ff730f0000c030f000307c3fd
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff3c3fff0ff0cffff0030c30cc03e3ffcbfff2cc00ff03f
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 22005587217
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330f0fecff8fc30fc83fd0cc8ff000c0cf0030703e
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 23285587217
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10ff4ff000c0cf00fc00c1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333ff3fec0fb0fe0ff8cc3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 24565587217
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83fd0cc83f23fc00c100c0cf00fc03c1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0ccff0ffccc3c3f83fecff83c3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 245595217
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c3fe03fb0fecff83320f043fd3fc003033c03f0030703e
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 248643217
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33eccf833200c00c1330703e
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1531843257
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d24000d984000000320101ee000f1468bb8003c5101e801e2510fba007894400000000600f7a00001805de800006037ba0078944
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38009bba01e83c462b8fba0f118aedee83c462ba8b7000048e00000190e08000623138201dc00012380000f1189e
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799167022689) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d1601e2378fbde231dd2def788c774800380788dedee801b1728003e231dd2dd160026ee807a006c5ca3ee801b172807de231dd2
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bd8f11a47000e3c4691c07d8f11a473ef63c4691cf458003733000e000dc4c07b8000a27a2ee000289f7458003733
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3798227978462) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1049448455098) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c440018000), (unpackWindows 12 3 5 0xdef67dec07dd17701efbdd0fba00f4dd167a2c0038000), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799167022689) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3798227978462) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1049448455098) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1531843457
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf3cff0300f3ccf0000c3c030f03c3c3f0
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0733c13cf04f0c1cc00400c1cc3073cc1
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c33e0ccf803f200cc830f20f3c8c03e
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff0f0c33cf00f033f830c30f30cf30f
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 2811843217
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320ccb0c100c30010307032
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00ccc3f30f03efcc8cf2f3c8c03
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 7931843337
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cb03e330c0c100c000c3030332
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 7931843397
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8cc3003c33200c0c0c0304cf2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 7931843537
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83c10cc8cf23cf00fc00c03f030f00c1
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccc3ccfb0fecff8fc3
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 7931843597
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cfccf8cc3f03c33233c8c3c00c0330030703e
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 14331859217
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403203070c100c3c30000700d
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc03330fcc333cbcf2ccc8f32fccb03e
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 14331867217
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fccf2f3cb03e3337ccd00c3c300304332
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 14331875217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcc300ff03ff3cb03e3ccbf3233c8cc3
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 14331899217
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x360596100400000000e05961d0077db81181635c000000000000c4010000000e0596100535132c3811811584d44cb460460456001df6c0000003000000000000000c0135132c0000003004d44cb0000e0456001df6c00e058d70
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x77c38163606d0001df46058d81b401ce4c00e059c51007393811816714400077c00000e06d1ce4d40000e0593473935038118164d39351300000380b4e4d44c00e04602d39351381181180b473935118118164d
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 95395616285) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1ce4d40000034e087393503816353820001ce46059c653800073800e05935a0001ce58d8164d6800001c000025f3a0000078167197ce800000205961070200000781636059f40000000003107020001ce000000243800073838167194e
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x77c381671b670001df46059c6d9ce4d44e046058b370073930000e0516c01ce4e058d8145b000007360596384c00077c000001b273935130000002c3c00001c00000ce130000070e0596384ce4d44c00e058b37
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 520505581239489410) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924149024381) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 6 0x4604600e04608163600000e046059c0e059c81181658d8160038163605960e059681181100381146058d0e058d000003000000), (unpackWindows 7 4 6 0x1df1ce4d43935130073930001ce000007000000), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 3) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 3) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 3) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 95395616285) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 3) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 3) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 3) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 520505581239489410) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 3) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924149024381) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 14331955217
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fccf2f3cb03e33f7cfd00c3c300304332
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 20731843337
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcff03eccf8cc3030433200c030c3330cf2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 20731843397
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f833233c8ff23f300c100c00f033303c1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcfc3c3fb3fe330fc3f
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 20731843537
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc83fc00c03f033f0ffc
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccc3c0fb0fecff8fc3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 20731843597
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c8ffc00c03f033f00c1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcfc3c3fb3fe330fc3f
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 255043217
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x303e330c0300304332
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1538243217
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ff32330fcc30ccb33200c00c1c304f32
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 2818243217
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30f003fcc8003300f332c0c8332c30403000040c100c8f32
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 4098243217
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f00f300c003c00ccc33cc8332cccb0c100c00c100cbf32
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 7938251237
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332330c0c100c0c3000300cd
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 7938251257
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3040cdc33700c0007c3000c0c3000300c1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c03f003300ccc33ccbf32c0c8332ccc8003
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 7938251277
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd003300c00c0c30f0c00c1
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3fcc80030ccb3323ccb003
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 7938251297
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0cc8003330c0c100c0c3000300cd
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 7938251337
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332330c0c100c0c3000300cd
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 7938251357
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00100007000130004000c000c03030cc0c3000c
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032000cb0032300c8c0cdc030400cdc0337c0cd
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000330ccbc3320000c0332cc0c8f032fc0cb0332
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c30c3cc30cf003f000c3003cc00ff003
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 7938251377
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf33700c0307c3000c0c3000330c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00f300fc03330ff32000f332f0c83323ccb003
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 7938251397
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0cc8003330c0c100c0c3000300cd
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 7938251437
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332330c0c100c0c3000f00cd
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 7938251477
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd00f303c00c0c30f0c00c1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3fcc80030ccb3323ccb003
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 7938251497
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3fcc80030ccb3323ccb003
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 7938251537
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33cfc30cc8cc3c03c3c10cf00c103c003030c0f3000f00cd
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 7938251557
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332330c0c100c0c3000f00cd
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 7938251577
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2330f00f03040cd00c0c3000f0332
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 7938251597
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0c3330c00f03040cd00c0c3000f0332
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 7938259217
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340c1c307c3000c0c30000400d
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c03f003300ccc33ccbf32c0c8332ccc8003
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 7941467217
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c00e330c0cd00c0c300304332
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 7944667217
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c334ccdf3340c1c307c3000c0c3000040cd
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c03f003300ccc3003b00eccc8f32fcc8003
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 7947867217
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320ccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3c0380033ccbf32003b003
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 7957467217
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c00e330c0cd00c0c300304332
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 7960667217
noncomputable def c1008tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13007c01030400100c0c30f0c3001
noncomputable def c1008tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340cdc034c0df0370cd
noncomputable def c1008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1008tll c1008tlr
noncomputable def c1008trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bf32003b33230cbc320cc8f32
noncomputable def c1008trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3f30cc03f038003c00fc03
noncomputable def c1008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1008trl c1008trr
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tll_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tll.values = true := by
  decide +kernel
theorem c1008tlr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tlr.values = true := by
  decide +kernel
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1008tll c1008tlr (by decide +kernel) c1008tll_closed c1008tlr_closed
theorem c1008trl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008trl.values = true := by
  decide +kernel
theorem c1008trr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008trr.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1008trl c1008trr (by decide +kernel) c1008trl_closed c1008trr_closed
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 7967067217
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0038003330c0cd00c0c300304332
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 7973467217
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c03e330c0cd00c0c300304332
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 7976667217
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0cc803e330c0c100c0c3030040cd
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 7979867217
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320ccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3c0f80033ccbf3200fb003
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 7983067217
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3c0f80033ccbf3200fb003
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 7989467217
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33cfc30cf8cc3c03c3320f040cd03c003030c0f30030403e
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 7999067217
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0c3330c00f033433200c0c30030403e
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 7938275217
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3003c0cd00c0c300304332
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 7938291217
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0cc8cc3c03c0c100c0c300cc00cd
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 7957499217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc320030430c1003340c30000c0c0300c0c00301
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303cc00fc303c30c300c3833033030f000f
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 7967099217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320c30400cd030c80301000c0c0300c0c000c1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c30c000fc003c00c30300c03030cc0cc0c3
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 7989499217
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x332033340c3200f0400c10c30400cd033c03c300ccc03030000c0c030330c00301
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf30c3cc0cf3303cc00fc303f030f0cf0cccc30f30cc0c300cf833030c30f000f
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 7999099217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830c1003340c32030c00301000c0c0300c0c000c1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3003f0c0f3303c0cc30cc0cc0c30c30f000f
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 7938307217
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0cc8cc3030403030c00cd
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
