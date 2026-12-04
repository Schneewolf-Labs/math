import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1870M : Machine 4 := unpackMachine4 2601037557
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7c0313c0c400f13c3f3f0fc000c0c0fcf03f0c031
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf37f3f13c037f00d0cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f30fe3c3fbf0fefc0c8303e3cf37f3cdcc0c830fe
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0fc3c3ccf0f3c03ff00f03c3fcf0f
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 7721037557
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313fcc4fcfc000c00c303c3f0fffc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ffffc8303e0f0fbff320ff37f032ff0cbf3f2
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 15401037557
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d0cf3433f13cfc7f3f13c0c7f031000c0f0fcfc3f000f1
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3c3fbf0fefcf37f0320c0f8f03f
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 20521037557
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f034ff0d00fc4ff31003c4f00d3c0c4fcfc3fff000fc000c00cf03c3f0fc31
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f03cfc3cfe0f0f830fe0c0fff3f2fffcbfc320ff37f032ffcc8303e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 23081037557
noncomputable def c1874tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3313fff0f0313f0c4fcfc000c003f03c3f0f3fc
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd3f33433cd3cf343f0d003c40ff10cc34f0cd
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1874tll c1874tlr
noncomputable def c1874trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f2fc3c80cf2ff3cbff32fc0cbfc32fccc800f2
noncomputable def c1874trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f030fc333f03cfc33fe0c0f83c3e033f83ffe
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1874t⟩
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tll.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlr.values = true := by
  decide +kernel
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trl.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trr.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1321077557
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333fc323ff7ffd30fbcf103c4cf1f3f0030c0f0cfcf0c43fd
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 3881077557
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc3e333fc323ff7ffdc0f83fd03c70f130c403033f3cfcf0c73fd
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 7721077557
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff40cfd0cff4ff313f0c4f331003c4fffc3f3f0f3fc0fcf00030030f0333c3c3f0f031
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf0fc3c3c3e0cc3cf0cffffcbfcf2fcfcbff32ff0cbf332fc3c8303e
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 10281077557
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33c7cf10ff7c3100c0cfcf3f00f1
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff3e333c33ef0c8c3ef0f8f3e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 14121077557
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc320ff4ffdfff4c3e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 16681077557
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3efff7c32f0f80f10ff7cfc00c0cfcf0c4ffd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 20521077557
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff40ffd3c3f400f103fc433fd3fff00ffc0fff033fc000c0f0fc3cff0f031
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fc3ffefc0fc303e3fff7f0320cffbf0ff
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 21801077557
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff7c3230f80f10ff7cfc00c0cfcf0c4ffd
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 1321117557
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031fc0c403fc30ff3c3fcf03f0f0fc000c3c03c303f3f0fc
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f43ff13ffc7fff13cfc7f3f13c3c7f0f10cfc40ff1
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf03e3c3fbf0fefcff7f032fc3f433fd3cff4303e
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffcff8f0cffc33ff3cf
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 7721117557
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4de2001d6d53789d745b50001370ca0400280ed9a5000aba36694054d1746dc01520000a04054800769400000000600000366e180015275d1b700000003281
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9b80eba472a6eba2e91ca9bae8d8ce000076cdc5c00051b3717000a0001238002b66e48e015276ceee4054d1b3bb92a4a0000e08a9b80ed8ce
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338101941685) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x145d0eba51b33b66d9b974680ed5d1603ac0038000), (unpackWindows 4 3 5 0x2a6e02a40028000), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338101941685) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 10281117557
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc403f10cfc4fcf1fc3c43cf1ff3c430f1fc0c400f1fc3f00030033c0f0fc3c0c4f0f1
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf32ffff7f0323cff7fcfd0cff7f3fdffcf7f03d3fcf7fff10ffc4fff13c0f7f0fd
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3f83cfe3f3f8f0feffcf830fefc3f83f3efccf80f3e0ccf8f03efc0f8033e3ccf8ff3e
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcffcf3ffccf3cf3c0fcf0f33cf0cffc33ffffefcff8fffe0c33cfccf
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 15401117557
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffff0320c0f800f1000c0f0fc3c0c433fd
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 16681117557
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c8303e3cff7f0fd0cff7f3fdfc0f7f031003c7f0fc000c0f0fc3c0c4f0fd
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff3fe3c3fc33fe3c3fbf0fe3cff833ff
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 20521117557
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd003c40ff13c3f40ffc000c00ff03c3f0f031
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc33fe3fff7f0320c0f83ffe
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 23081117557
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff4f0fd0cff4f3fd3c0c400f1000c00ff03c3f00ff1
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fff833ff03ffc33fefc0c80ff20c0f80ffe
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1320997577
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3ffbffe0ffbc3230fb3fe33340f1c3c7cfc00c0cfcf0c7ccd
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 7720997577
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337c3103c4cfc00c0c30f0c3cfc
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fffe003c3fef337c3230f8ffe
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 9000997577
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb00f0ffbc3230f8ffe3337c3103c7cfc00c0cfc30c7ccd
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 10280997577
noncomputable def c1893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3313fcc4f0313cff0fffc3f0c4f0fc0f3f000fc000c00ff00c3f0fcfc
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c8fc320c0c8f032fc0c8fccd3cf34f0cd03fc430cd0f334ffcd
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1893tll c1893tlr
noncomputable def c1893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe0cff8303efcfcbfff20f0fbf0f2ff3c8ff323cccbf332ffcc803f2
noncomputable def c1893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3fcfcff3c3fc0cff333cc30ff0c3ccc0f3003fc00ff303ccf0f
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1893t⟩
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tll.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlr.values = true := by
  decide +kernel
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trl.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trr.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 14120997577
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10337cfc00c0c3033f3c31
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3ffbffe00fc3fef337c3230fb3fe
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 15400997577
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefff83fef0c8c3ecff8ccd03c70f130c403033f3cfcf0c7ccd
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 20520997577
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc0f0fc
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 21800997577
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefffbc3ef0c8c3e0ff8ccd33c7cf1f0c403033f3cfc03c7ccd
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 23080997577
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c8ffcdfc0c8f3cd3c33433cd0ff3400f10fff0f0310cff0003003fc0f0fc03ff00ff1
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccffff03ffc03f303fcc3ff03ff8303e0cff83ff23cfc80ff23ffc83ffe
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1321037577
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc7c0d0fc4cf1f3c4ff1f0c4cfcf3f00f000c3030c3c00f1
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03fffe303c30f0ff8cfef3f8c3ef337c32f0f8ffe
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 2601037577
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4ccdf337c3100c0cfcf3f00f1
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fffe0ffb3fe3ff830f
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 7721037577
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c31fcc7cfc3ff3ffc30f3c3c00c03f000f0cfc
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccd3037c0df3c43f1ffc4f0d
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e3cfbf3ef3cbff2f0cbf3203c8c3e
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffff800ff3f83fe3ff8c0f
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 10281037577
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31f3f0ffc00c00f033f3ffc
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37c0df3c43f1ffc7f0d
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbff2f0cbf32f3c803e
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffef3f83fe3ff8c0f
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15401037577
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3100c0cfcf3f00f1
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe30fbc3e0ffbffe
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 16681037577
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdf0340f10fc4ccdfff03fc3ff0cfc00c03f0f3f3c31
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fcffefffbc3f33fbff230f83f233cbcf23fc83fe
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 20521037577
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f3f0ffcfff00fc00c00f00fc0cfc
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc34ccdf337ff103c7cf10fc7c0d
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1905tll c1905tlr
noncomputable def c1905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f2f0cbf32f3cbff2
noncomputable def c1905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffef3f83fe3ff8c3f
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trl.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trr.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 23081037577
noncomputable def c1906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f1f3f0ffc00c03f033f3ffc
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34f0dffc4c0df037f0d
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1906tll c1906tlr
noncomputable def c1906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8f3efcf80feffc8c3efcc80f2f3cbc3e
noncomputable def c1906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0ff8ffefff8c3f
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1906t⟩
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tll.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tlr.values = true := by
  decide +kernel
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trl.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trr.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 1321077577
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7cfc00c303033f3c31
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbc3ef3f7c3230f83fe
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 2601077577
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16757d5eb00599db57ac82e157d5eb26b855f57ac9ae0001da520b81db57ac00000000600054800769482e0001da526b81db57ac
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82e157d56f60b81db55bd9ae076d56f40599db55bd82e0001d6d66b800075b582e00000a066b800002810000000ca0405980075b5
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c16fabeb08b3580edac25c16dabeb08b35b6afac2000a000123800280ed9a6016757d56f4a9280003825c0a0000e0970580edac2
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd6fabe15d705b6af8572cd6dabe15d705beaf8572cd6000207d70580ed857000adabe738002beaf9ce5c16000207cb3580ed857
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770341272258) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660822373821) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157d4edabeaf6d5e03b40038000), (unpackWindows 8 3 5 0x16735c20b8166b5c1602a40028000), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770341272258) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660822373821) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 3881077577
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03c70f1f3f7cfc30c7cf000c0cf033f3c31
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef03cc3e0ffbc32fff7032c0fb3fe
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 10281077577
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc0f0ff8c3ef0f8ffef3f40f133f7cfc00c0cfcf0c7c32
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 14121077577
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 15401077577
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f7cfc00c0cfcf0c7cfd
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 16681077577
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f7cfc00c0cfcf0c7cfd
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 20521077577
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f7cfc00c0cfcf0c7cfd
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 21801077577
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f7cfc00c0cfcf0c7cfd
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 1321117577
noncomputable def c1916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f00fc00c03f0c0f30fc
noncomputable def c1916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f13ff3ffcf0c43f1
noncomputable def c1916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1916tll c1916tlr
noncomputable def c1916trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffcbcf2fff7c3233c83f2
noncomputable def c1916trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0ff8ffefffbccf
noncomputable def c1916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1916trl c1916trr
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1916t⟩
theorem c1916tll_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tll.values = true := by
  decide +kernel
theorem c1916tlr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tlr.values = true := by
  decide +kernel
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1916tll c1916tlr (by decide +kernel) c1916tll_closed c1916tlr_closed
theorem c1916trl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916trl.values = true := by
  decide +kernel
theorem c1916trr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916trr.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1916trl c1916trr (by decide +kernel) c1916trl_closed c1916trr_closed
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 3881117577
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e30f4cfdf3f7c3103c7cfc00c0cfc30c70f1
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cffefff83fe03fb0fecff80cf
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 7721117577
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c4cfcf3f0ffc0cf0f3c00c03300fc3f3c
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4f3dfcf4cfdffc4c3d03c7cf10fc7c3d
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1918tll c1918tlr
noncomputable def c1918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03f8c3ef0f8f3e03cbcf2fff7c32fccbff2
noncomputable def c1918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffff80cff3f83fe3ff8ccf
noncomputable def c1918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1918trl c1918trr
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918trl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trl.values = true := by
  decide +kernel
theorem c1918trr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trr.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1918trl c1918trr (by decide +kernel) c1918trl_closed c1918trr_closed
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 10281117577
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c31fcc40f1f3f0ffc00c00f033f3ffc
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7c3d0fc4ff1ffc7f3d
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbff20ccbf32f3c8c3e
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffef3f83fe3ff8ccf
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 14121117577
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ff8c3e0ffbffef3f40f133f7cfc00c0cfcf0c7c32
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 15401117577
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ff8c3e0ffbffef3f40f133f7cfc00c0cfcf0c7c32
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 16681117577
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f7c32f0c40f100c0cfcf3f3c3d
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe33fbcfe0ff8cff
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 20521117577
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfe0ff83f2fff7c3230f8ffe
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 23081117577
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f7c3103c4cfc00c03f0f3f03f1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0ff8ffe0fc8c3e33fbffe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 1576965597
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80c303c70f1f0c8cfcf3f00fc00c003cc3f3c31
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfff0c00f0f0f3c33f0c0cf
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 2216965597
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c32f0c40f133c70fc33f303c00c303003f3cfc
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cff3ffcfcf3f0f8cf30fcfc0f
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 2600989597
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef0c803e0f3c0cd03c70f130c403033f3cfcf0c70cd
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 2601053597
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfc3f7c3230fb0cf
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 2601061597
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fb0fdf0c83cf30f40f1c3c7cfc00c0cfcf0c40fd
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 2601069597
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fc3230fb3cf03f40f1c3c7cfc00c0cfcf0c70fd
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 2601093597
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4f031003c40ff13c3f033fc000c033f003fc03ffc
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c33fe0fff833cf3fff7f03200ff4f3fd03ff4303e
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 2601101597
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fdffc7c3dc3f40f10fc7cfc00c0cfcf0c4ff1
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3ffbffe0f3cc3e33fbffdcff4ffdf0cbcfe
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 3880973597
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7cfc00c303033f3c31
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fef0c8c3ef0fb0fe
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 3880989597
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340f1c3c4c0d33f3cfc00c0cf0f3c3c31
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80feff37032f0cb0fe
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 3881029597
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f13034c3100c0cfcf3f3c31
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fec0f8c3e03f83cf
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 3881053597
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f7c3103c70f133f3cfc00c3c30f0f0c31
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf03fb0fef0cb03e30f8ccf
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 3881061597
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cf30f40f1c3c7cfc00c0cfcf0c7c32
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 3881069597
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cf30f40f1c3c7cfc00c0cfcf0c7c32
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 3881101597
noncomputable def c1939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c3100c0cfcf3f00f1
noncomputable def c1939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdffc4c3df0f70fd
noncomputable def c1939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1939tll c1939tlr
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fffecff8ffe0f3fcfec3f8cfe30f8ffdfff7c3203f83fe
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tll_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tll.values = true := by
  decide +kernel
theorem c1939tlr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tlr.values = true := by
  decide +kernel
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1939tll c1939tlr (by decide +kernel) c1939tll_closed c1939tlr_closed
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 3881109597
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cf30f40f1c3c7cfc00c0cfcf0c7c32
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 3881117597
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f130f4c3100c0cfcf3f3c31
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f80fec3fb0cf
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 5224965597
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cc3ec3c7c32f0c403033f3cfc03c4003
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 5544965597
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f133c7cf1f3f3c3100c303033f00f1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0f8003003f0cf
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 5608965597
noncomputable def c1944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5de8281000177eb3040558000281041977ddf919265df77e40000000ca04b4600177e4000177ddf900005df77940000000060005580077946498005df90002ddf77e4
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c82efbea83320bbefa8002beefba2a3320002e8800282efba200320bbefa8ab28000382000a00016399265dfacc92d1800233241065dfacc9000b77eb3464cc8000ba2
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728187501769) c1944tll c1944tlr
noncomputable def c1944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24c902efd3301680bbf4cc00280efa2f0000fbbe05cb46000091f83240bbf4ce4c90000403a324000100e0ccbeefbea0032fbbefa805cbeefbea9332fbbefa80003eef403
noncomputable def c1944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1063eef95f6498fbbe57c10602ef95f932577dd8fd926000095f64980bbe57e4c9001763f002177dd8fc05a000763f8324fbbf4ce4c93eefd338324005d8fe0c95df763f
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2213477683) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2528799292394) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb80177dde0bbc0038000), (unpackWindows 10 3 5 0x5a499283240040b46324c041802ac0028000), c1944t⟩
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  decide +kernel
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728187501769) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2213477683) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2528799292394) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 5928965597
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f1c3c4c3100c0cfcf3f3c31
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 6248965597
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cc3ec3c7c32f0c403033f3cfc03c4033
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 7784965597
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cffc0c8303e0330cf031000c00f3c3c3f000f1
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 7976965597
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4f0313f0c4ff313c3f0fcfc000c00c3003cf0fffc
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0cc303c3c33cffffc8303eff0cbff32fcfc83c3e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 8168965597
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4033103cc403fc000c00f3c3c3f00ffc
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0cc303f0c3ff20c3c83cf20cfc8303e
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 8296965597
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c8ff313f0c4f331003c4f3fc3fff0f0fc000c00f3c3f3f0f031
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c03030000c0c030330ffff20c0fbfcf2ffccbf0f2fcfc83c3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 8616965597
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f0323c0c4fc313fcc4f0fc3f3f00c3c000c0003c03cf0fffc
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0c03c3c0f0fc3c3c3e003cffff2ffccbf3f20c0f80cf3
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 8936965597
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3c303e033cc03f33c0c400f1000c00f3c3c3f3f032
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 9000989597
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c96000247532a00f1a25951200024740003731281000076d9c56944800091d01520000a0694480078c84c96001e3200001db98b80000000060005480076949512001e3200000003281
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c03b736800280edb27a528001d31932a00074c69528001d3180029db94c6000a000123a899000038292e40000e0805480ed965a52803c6894a9900f1a2d2a4a0000e08a9900075b6
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562485852709) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b7203b40038000), (unpackWindows 10 3 5 0x294a4a944ca854c9325d289951202a40028000), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562485852709) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 9001013597
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313fcc4fcfc000c00c303c3f0fffc
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0c0f83c3e0cf3ff3f2fc0cbfc32ffccbfff2
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 9001029597
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0d03c3403f13fcc400f13c034fffc3c0c4f0fc000c000f03f3f0fc31
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0f0f830fe0f3fbf3f2fffcbfc32fc0c80c32ffcc8303e
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 9001061597
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f433f13cfc7f3f13c0c7f031000c0f0fcfc3f000f1
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3ff0fe0cf3cf3cffc0c8303e0fcf4ff3dffcf4f0fe
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 9001101597
noncomputable def c1957tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff13c0f403f13cfc40ff13c0c400f1000c0f0fcfc3f00cf1
noncomputable def c1957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f7f0fd033f43cfdffcf430fd03cf43f3d3fcf4f0fd
noncomputable def c1957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1957tll c1957tlr
noncomputable def c1957trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0fcf8fffdffff7f032fcff40ffd00ff433fd3cff43ffd
noncomputable def c1957trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3ffffe0cf3cf3cf0cffbf3fefc3f83cfeff3f83ffe
noncomputable def c1957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1957trl c1957trr
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1957t⟩
theorem c1957tll_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tll.values = true := by
  decide +kernel
theorem c1957tlr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tlr.values = true := by
  decide +kernel
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1957tll c1957tlr (by decide +kernel) c1957tll_closed c1957tlr_closed
theorem c1957trl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trl.values = true := by
  decide +kernel
theorem c1957trr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trr.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1957trl c1957trr (by decide +kernel) c1957trl_closed c1957trr_closed
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 9001109597
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff833cf033c8fcfdfc0c8303e03cf400f103fc4f0fc000c003f03c0c4f0fd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 10280973597
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc7f3f13c3c7f0f10cfc4f031fc0c4f0fc000c3c030fc3f000f1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c3fbf0fe0cf3c3f3e3fcfbf03efc0c8303e03cfbff3e
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 10280989597
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f10cfc7f0fc3c0c400f13c3c3f0f0000c030f0cc3c0f0fc
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf3703cd30f37c3cdcc037f00d3cfc7f3f10c03403cd
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ecfcfb0f3e33cfbcf3efc0c8303efcf34c032f00c80f3e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3ff0fe0cf3f33cf303fbc0feffcf800fec03f8f0fe
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 10281013597
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff0cfcf3f0ffcf0f0f3c00c00f030f3f3c
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337ff1f037f0df3c43f1fcc40f133c4ff1
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3ef3cbff2f0c8332fcc8c3e
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff3f8ffefff8ccf
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 10281029597
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc00c00f033f0ffc
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0dfc34ff133c7cf10fc7ff1
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1962tll c1962tlr
noncomputable def c1962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbcf2f0c8332fccbff2
noncomputable def c1962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1962trl c1962trr
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962trl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962trl.values = true := by
  decide +kernel
theorem c1962trr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962trr.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1962trl c1962trr (by decide +kernel) c1962trl_closed c1962trr_closed
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 10281037597
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31f3f0ffc00c00f033f3ffc
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbf0df337fcd3fc7ff133c7cf10fc7c0d
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1963tll c1963tlr
noncomputable def c1963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833e3cfbf3e00f8c3efccbcf2ffcbc3e
noncomputable def c1963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c3cf3f3fc0f3ffbffe303cf0f
noncomputable def c1963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1963trl c1963trr
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963trl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963trl.values = true := by
  decide +kernel
theorem c1963trr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963trr.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1963trl c1963trr (by decide +kernel) c1963trl_closed c1963trr_closed
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 10281053597
noncomputable def c1964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff3c3cfcf0cfc03c3cf000c3c30fcc3ff0
noncomputable def c1964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ff1ffc7c3d33c7cf1f0c7f3103c43f1
noncomputable def c1964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1964tll c1964tlr
noncomputable def c1964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbcf2ffc8c3ef0c8332f3f4ffdfff7f32
noncomputable def c1964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c1964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1964trl c1964trr
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1964t⟩
theorem c1964tll_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tll.values = true := by
  decide +kernel
theorem c1964tlr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tlr.values = true := by
  decide +kernel
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1964tll c1964tlr (by decide +kernel) c1964tll_closed c1964tlr_closed
theorem c1964trl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964trl.values = true := by
  decide +kernel
theorem c1964trr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964trr.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1964trl c1964trr (by decide +kernel) c1964trl_closed c1964trr_closed
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 10281061597
noncomputable def c1965tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc00c00f033f0ffc
noncomputable def c1965tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4ff133c7cf10fc7ff1
noncomputable def c1965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1965tll c1965tlr
noncomputable def c1965trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbcf2f0c8332fccbff2
noncomputable def c1965trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1965trl c1965trr
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1965t⟩
theorem c1965tll_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tll.values = true := by
  decide +kernel
theorem c1965tlr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tlr.values = true := by
  decide +kernel
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1965tll c1965tlr (by decide +kernel) c1965tll_closed c1965tlr_closed
theorem c1965trl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965trl.values = true := by
  decide +kernel
theorem c1965trr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965trr.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1965trl c1965trr (by decide +kernel) c1965trl_closed c1965trr_closed
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 10281069597
noncomputable def c1966tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc00c00f033f0ffc
noncomputable def c1966tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4ff133c7cf10fc7ff1
noncomputable def c1966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1966tll c1966tlr
noncomputable def c1966trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbcf2f0c8332fccbff2
noncomputable def c1966trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1966trl c1966trr
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1966t⟩
theorem c1966tll_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tll.values = true := by
  decide +kernel
theorem c1966tlr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tlr.values = true := by
  decide +kernel
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1966tll c1966tlr (by decide +kernel) c1966tll_closed c1966tlr_closed
theorem c1966trl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966trl.values = true := by
  decide +kernel
theorem c1966trr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966trr.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1966trl c1966trr (by decide +kernel) c1966trl_closed c1966trr_closed
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 10281093597
noncomputable def c1967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc00c00f033f0ffc
noncomputable def c1967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4ff133c7cf10fc7ff1
noncomputable def c1967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1967tll c1967tlr
noncomputable def c1967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbcf2f0c8332fccbff2
noncomputable def c1967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1967trl c1967trr
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1967t⟩
theorem c1967tll_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tll.values = true := by
  decide +kernel
theorem c1967tlr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tlr.values = true := by
  decide +kernel
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1967tll c1967tlr (by decide +kernel) c1967tll_closed c1967tlr_closed
theorem c1967trl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967trl.values = true := by
  decide +kernel
theorem c1967trr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967trr.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1967trl c1967trr (by decide +kernel) c1967trl_closed c1967trr_closed
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
