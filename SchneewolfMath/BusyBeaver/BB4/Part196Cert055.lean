import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c4479M : Machine 4 := unpackMachine4 17189503217
noncomputable def c4479tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c4479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc323cf34ffcd3c0c8f0cd03034330d0fc34fccd
noncomputable def c4479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4479tll c4479tlr
noncomputable def c4479trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc033ccf8ff3efc00cf03e3fcc800f200fc8fc3e
noncomputable def c4479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0c0fc3c3f0c3fff3c3ffc0ff0c3ff30fffc3
noncomputable def c4479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258819) c4479trl c4479trr
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4479t⟩
theorem c4479tll_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479tll.values = true := by
  decide +kernel
theorem c4479tlr_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479tlr.values = true := by
  decide +kernel
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4479tll c4479tlr (by decide +kernel) c4479tll_closed c4479tlr_closed
theorem c4479trl_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479trl.values = true := by
  decide +kernel
theorem c4479trr_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479trr.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258819) c4479trl c4479trr (by decide +kernel) c4479trl_closed c4479trr_closed
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 2) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 17253503217
noncomputable def c4480tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bee01e372af7b8000da27dee000f72b6db8000da20001ca14e08077800058e6dee000368afb6800038201de000f0b40038078e3d00018e50a0400000001803bd60000600000000328100003c728740000065382
noncomputable def c4480tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef88078973bdee0022fbcefb8072bef6dee0022fbdf7d8003963db6e0022fbdf7b8008befbeda0022e7c0038003797000f8e51e5ef7d8000403db4e000100db7d8000403bdf60001a3c0778f12bc7
noncomputable def c4480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093882578) c4480tl c4480tr
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf1c00f18e500018000), (unpackWindows 10 3 5 0x2f7ddef77deedbdcefbedb701df7db40038000), c4480t⟩
theorem c4480tl_closed : every (GhostNGram.checkLocal c4480M c4480S 2) c4480tl.values = true := by
  decide +kernel
theorem c4480tr_closed : every (GhostNGram.checkLocal c4480M c4480S 2) c4480tr.values = true := by
  decide +kernel
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 2) c4480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093882578) c4480tl c4480tr (by decide +kernel) c4480tl_closed c4480tr_closed
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 17381503217
noncomputable def c4481tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b6d2c2d000e01d30b40000e9891d00014c48a040005a5891d01d6000e8956f880036d00000000ca056f88db66c800000000600eb480001805be366d9b200004b12281
noncomputable def c4481tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeb7b6d28e33ade01d238c003cb1259701d63a61f280038003597000f4c4965c000624538201d60001238eb7b6cdb4501d766da4f4eb7806db4500000194e08075da587ca
noncomputable def c4481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31555545405) c4481tl c4481tr
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1d316962cdb0db600e94c4a58936d26d9a01b40018000), (unpackWindows 4 3 5 0x3ade03ac0038000), c4481t⟩
theorem c4481tl_closed : every (GhostNGram.checkLocal c4481M c4481S 2) c4481tl.values = true := by
  decide +kernel
theorem c4481tr_closed : every (GhostNGram.checkLocal c4481M c4481S 2) c4481tr.values = true := by
  decide +kernel
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 2) c4481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31555545405) c4481tl c4481tr (by decide +kernel) c4481tl_closed c4481tr_closed
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 17509503217
noncomputable def c4482tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c5a0000e080038076c3d49d20000e09a74800038200016c50a040000ed8a1d00000000600ef580001800000000ca040778003b2d
noncomputable def c4482tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da78e338800068f000e000de5c003db147977c66000e368e93800048300018a14e08077800058e01de3b6234a2d38000483
noncomputable def c4482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4482tl c4482tr
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0xf8ce3389df101df38b5a74a4e98b4e749c0038000), c4482t⟩
theorem c4482tl_closed : every (GhostNGram.checkLocal c4482M c4482S 2) c4482tl.values = true := by
  decide +kernel
theorem c4482tr_closed : every (GhostNGram.checkLocal c4482M c4482S 2) c4482tr.values = true := by
  decide +kernel
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 2) c4482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4482tl c4482tr (by decide +kernel) c4482tl_closed c4482tr_closed
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 17573503217
noncomputable def c4483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18a14e080038076c3d9cda0000e08000006538200016c50a040000ed8a1d00000000600ef580001800000000ca040778003b2d
noncomputable def c4483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da78c0038003797000f6c51e5df1980039db3a52000120d294800048301de3b6234a6d3800048369d2000120e339800068f
noncomputable def c4483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038414) c4483tl c4483tr
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0x119cdf199df101df39b52949d2969d3369c0038000), c4483t⟩
theorem c4483tl_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tl.values = true := by
  decide +kernel
theorem c4483tr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tr.values = true := by
  decide +kernel
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038414) c4483tl c4483tr (by decide +kernel) c4483tl_closed c4483tr_closed
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 17765503217
noncomputable def c4484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c4484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc323cf34ffcd3c0c8f0cd03034330d0fc34fccd
noncomputable def c4484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4484tll c4484tlr
noncomputable def c4484trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc333ccf8ff3efc0ccf03e3fcc800f200fc8fc3e
noncomputable def c4484trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0c0fc3c3f0c3fff3f3ffccff0f3ff3cffff3
noncomputable def c4484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c4484trl c4484trr
noncomputable def c4484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c4484tl c4484tr
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4484t⟩
theorem c4484tll_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tll.values = true := by
  decide +kernel
theorem c4484tlr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tlr.values = true := by
  decide +kernel
theorem c4484tl_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4484tll c4484tlr (by decide +kernel) c4484tll_closed c4484tlr_closed
theorem c4484trl_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484trl.values = true := by
  decide +kernel
theorem c4484trr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484trr.values = true := by
  decide +kernel
theorem c4484tr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c4484trl c4484trr (by decide +kernel) c4484trl_closed c4484trr_closed
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c4484tl c4484tr (by decide +kernel) c4484tl_closed c4484tr_closed
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 17893503217
noncomputable def c4485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175cb5b66e85d7366d9ba175c80766e85d723b35b6175cb6cd6d85d7236d9ba175c8dad6d85d72d6b5b6175c80036d800000000600eb480001805d7201b5b6175cd9ad6d8
noncomputable def c4485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeba8dadb653aead6b6d94075d9b6d5501d636db554075b5b6d553aea01b6d940758003b25000e01db4b40000eda91d00016d48a040006b5228100016d6a474003b6dad2d
noncomputable def c4485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4485tll c4485tlr
noncomputable def c4485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x758eda7ca01d6db69f28eba8edacc63aead6db318ebad9b6cc63aeadb6b318075800048e3aea01db31800000653823aea3b36d94ebab6cdb650001a914e08eba8db6cc6
noncomputable def c4485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ade3b6a3aceb7b6da8eb3ade36da3aceb7b5b68eb3adf66da3ac075b6d1abf01d76d46afc003eb52597000e000d65c003db5259701d63b46afceb780768eb
noncomputable def c4485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31636957130) c4485trl c4485trr
noncomputable def c4485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012229921637) c4485tl c4485tr
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5b5a6db43b6acdb35b61b6c01db5a95b526d9a3b36cd6b5ad1b5a01b40018000), (unpackWindows 4 3 5 0x3aea03ac0038000), c4485t⟩
theorem c4485tll_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tll.values = true := by
  decide +kernel
theorem c4485tlr_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tlr.values = true := by
  decide +kernel
theorem c4485tl_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4485tll c4485tlr (by decide +kernel) c4485tll_closed c4485tlr_closed
theorem c4485trl_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485trl.values = true := by
  decide +kernel
theorem c4485trr_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485trr.values = true := by
  decide +kernel
theorem c4485tr_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31636957130) c4485trl c4485trr (by decide +kernel) c4485trl_closed c4485trr_closed
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012229921637) c4485tl c4485tr (by decide +kernel) c4485tl_closed c4485tr_closed
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 16805511217
noncomputable def c4486tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0034c0cdf00c4fff0fffc000f1fcfc033f03cfc0f0f0000c3f030fc3c03ff0
noncomputable def c4486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff34f0320ff34cfcdf3f34ffcdfcf3433cd3cf34c3cd3c337f0cdf0f340fcd
noncomputable def c4486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c4486tll c4486tlr
noncomputable def c4486trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfbf33e3c0fbf0f200fc8333effcc83f323fccbf3320ccc8f33203cc8f0f2
noncomputable def c4486trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc30ff3ff0ff3c30ff0fffc30cf0cf0c3fc30fff3e0fcf8ff3efc00cf3c3
noncomputable def c4486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c4486trl c4486trr
noncomputable def c4486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c4486tl c4486tr
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4486t⟩
theorem c4486tll_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tll.values = true := by
  decide +kernel
theorem c4486tlr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tlr.values = true := by
  decide +kernel
theorem c4486tl_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c4486tll c4486tlr (by decide +kernel) c4486tll_closed c4486tlr_closed
theorem c4486trl_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486trl.values = true := by
  decide +kernel
theorem c4486trr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486trr.values = true := by
  decide +kernel
theorem c4486tr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c4486trl c4486trr (by decide +kernel) c4486trl_closed c4486trr_closed
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c4486tl c4486tr (by decide +kernel) c4486tl_closed c4486tr_closed
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 17125511217
noncomputable def c4487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f3c033f03cfc3ff30000c3f030ff0c0f0f0
noncomputable def c4487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd03c34f0cd3f334000d3ffc3fff0003c40c0d
noncomputable def c4487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c4487tll c4487tlr
noncomputable def c4487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333e00fc8f03e3f0f80c320ff34ffcd000c80f32
noncomputable def c4487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0cf0c3fc30c3fc3c030fcf8ff3e0c00c3f03
noncomputable def c4487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c4487trl c4487trr
noncomputable def c4487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4487tl c4487tr
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4487t⟩
theorem c4487tll_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tll.values = true := by
  decide +kernel
theorem c4487tlr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tlr.values = true := by
  decide +kernel
theorem c4487tl_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c4487tll c4487tlr (by decide +kernel) c4487tll_closed c4487tlr_closed
theorem c4487trl_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487trl.values = true := by
  decide +kernel
theorem c4487trr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487trr.values = true := by
  decide +kernel
theorem c4487tr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c4487trl c4487trr (by decide +kernel) c4487trl_closed c4487trr_closed
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4487tl c4487tr (by decide +kernel) c4487tl_closed c4487tr_closed
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 17189511217
noncomputable def c4488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f13c33433f0000c3f0303c3c03ff0
noncomputable def c4488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc33c30ff0c333e03cc803f23c0f80f3e
noncomputable def c4488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4488tl c4488tr
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4488t⟩
theorem c4488tl_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tl.values = true := by
  decide +kernel
theorem c4488tr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tr.values = true := by
  decide +kernel
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4488tl c4488tr (by decide +kernel) c4488tl_closed c4488tr_closed
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 17445511217
noncomputable def c4489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf34fff0003c4f0cd0cfc0f3f0000c3f0303c3c03ff0
noncomputable def c4489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff30c3fc0f3e0fcf833f300fc8f03e0ff34ffcd03cc8333e
noncomputable def c4489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4489tl c4489tr
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4489t⟩
theorem c4489tl_closed : every (GhostNGram.checkLocal c4489M c4489S 2) c4489tl.values = true := by
  decide +kernel
theorem c4489tr_closed : every (GhostNGram.checkLocal c4489M c4489S 2) c4489tr.values = true := by
  decide +kernel
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 2) c4489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4489tl c4489tr (by decide +kernel) c4489tl_closed c4489tr_closed
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 17765511217
noncomputable def c4490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f13c33433f0000c3f0303c3c03ff0
noncomputable def c4490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc33f30ffcc333e03cc803f23c0f80f3e
noncomputable def c4490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4490tl c4490tr
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4490t⟩
theorem c4490tl_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tl.values = true := by
  decide +kernel
theorem c4490tr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tr.values = true := by
  decide +kernel
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4490tl c4490tr (by decide +kernel) c4490tl_closed c4490tr_closed
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 16805519217
noncomputable def c4491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbccdf0c80f100c3c30c0c4ccd
noncomputable def c4491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcf3ffcffc3f0fcbc3ef00c33f
noncomputable def c4491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4491tl c4491tr
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4491t⟩
theorem c4491tl_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tl.values = true := by
  decide +kernel
theorem c4491tr_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tr.values = true := by
  decide +kernel
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4491tl c4491tr (by decide +kernel) c4491tl_closed c4491tr_closed
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 16869519217
noncomputable def c4492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f0c8cf2f3c8ccdf3340f100c3c30c3c7032
noncomputable def c4492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3ff00fc3fffcbc3e300c33f
noncomputable def c4492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4492tl c4492tr
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4492t⟩
theorem c4492tl_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tl.values = true := by
  decide +kernel
theorem c4492tr_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tr.values = true := by
  decide +kernel
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4492tl c4492tr (by decide +kernel) c4492tl_closed c4492tr_closed
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 16933519217
noncomputable def c4493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fc8ccdf3340f100c3c30c3c7c32
noncomputable def c4493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3ff00fc3ff0f8003c00c33f
noncomputable def c4493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4493tl c4493tr
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4493t⟩
theorem c4493tl_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tl.values = true := by
  decide +kernel
theorem c4493tr_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tr.values = true := by
  decide +kernel
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4493tl c4493tr (by decide +kernel) c4493tl_closed c4493tr_closed
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 17125519217
noncomputable def c4494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd30cbc323037c0d00c3c3003c4ccd
noncomputable def c4494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3f00fcc3f0fcbc3ef00fc3f
noncomputable def c4494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4494tl c4494tr
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4494t⟩
theorem c4494tl_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tl.values = true := by
  decide +kernel
theorem c4494tr_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tr.values = true := by
  decide +kernel
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4494tl c4494tr (by decide +kernel) c4494tl_closed c4494tr_closed
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 17189519217
noncomputable def c4495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c4495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcf3ffcffc3f30fbc3ef00c33f
noncomputable def c4495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4495tl c4495tr
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4495t⟩
theorem c4495tl_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495tl.values = true := by
  decide +kernel
theorem c4495tr_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495tr.values = true := by
  decide +kernel
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4495tl c4495tr (by decide +kernel) c4495tl_closed c4495tr_closed
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 17253519217
noncomputable def c4496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c4496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcf3ffcffc3ff0fbc0330fc33f
noncomputable def c4496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4496tl c4496tr
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4496t⟩
theorem c4496tl_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496tl.values = true := by
  decide +kernel
theorem c4496tr_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496tr.values = true := by
  decide +kernel
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4496tl c4496tr (by decide +kernel) c4496tl_closed c4496tr_closed
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 17381519217
noncomputable def c4497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4497t⟩
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  decide +kernel
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 17509519217
noncomputable def c4498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4498t⟩
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 1) c4498t.values = true := by
  decide +kernel
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 17573519217
noncomputable def c4499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4499t⟩
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  decide +kernel
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 17765519217
noncomputable def c4500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4500t⟩
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  decide +kernel
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 17893519217
noncomputable def c4501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c4501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33ff0fbc33f0fcf3f
noncomputable def c4501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4501tl c4501tr
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4501t⟩
theorem c4501tl_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tl.values = true := by
  decide +kernel
theorem c4501tr_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tr.values = true := by
  decide +kernel
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4501tl c4501tr (by decide +kernel) c4501tl_closed c4501tr_closed
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 16677535237
noncomputable def c4502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c7c0c3333c3000c3030c033ccc
noncomputable def c4502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffeffcbc3e0fcb3f23fc83fe
noncomputable def c4502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4502tl c4502tr
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4502t⟩
theorem c4502tl_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502tl.values = true := by
  decide +kernel
theorem c4502tr_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502tr.values = true := by
  decide +kernel
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4502tl c4502tr (by decide +kernel) c4502tl_closed c4502tr_closed
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 16677535337
noncomputable def c4503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33fccfdf3f43f23033c0c00c3c3000300f1
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4503t⟩
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503t.values = true := by
  decide +kernel
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 16677535357
noncomputable def c4504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33fccfdf3f43f203c4c3d00c3c30f033c3d
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4504t⟩
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  decide +kernel
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 16677535377
noncomputable def c4505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f230fbc3e03c4cfd00c3c30f033cfd
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4505t⟩
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505t.values = true := by
  decide +kernel
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 16677535437
noncomputable def c4506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff3f43f2f0f80f100c3c30f0f0cfd
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4506t⟩
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  decide +kernel
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 16677535457
noncomputable def c4507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8cff0fcbc3e33f80f133f7c3c00c3c30f0c7cfd
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4507t⟩
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  decide +kernel
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 16677535537
noncomputable def c4508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33fc3f20fc4cfdf3f7c3e
noncomputable def c4508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4508tl c4508tr
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4508t⟩
theorem c4508tl_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tl.values = true := by
  decide +kernel
theorem c4508tr_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tr.values = true := by
  decide +kernel
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4508tl c4508tr (by decide +kernel) c4508tl_closed c4508tr_closed
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 16677535557
noncomputable def c4509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff3f43f2f0f80f100c3c30f0f0cfd
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4509t⟩
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  decide +kernel
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
noncomputable def c4510M : Machine 4 := unpackMachine4 16677535577
noncomputable def c4510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fc3f2f0f8cfe03c4cfd00c3c30f0f3cfd
noncomputable def c4510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4510t⟩
theorem c4510t_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510t.values = true := by
  decide +kernel
noncomputable def c4510 : VerifiedNonhalting4 := ⟨c4510M,
  GhostNGram.check_neverHalts c4510M c4510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4510t_closed)⟩
noncomputable def c4511M : Machine 4 := unpackMachine4 16677535597
noncomputable def c4511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f2f0f8cff03c4cfd00c3c30f0f3cfd
noncomputable def c4511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4511t⟩
theorem c4511t_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511t.values = true := by
  decide +kernel
noncomputable def c4511 : VerifiedNonhalting4 := ⟨c4511M,
  GhostNGram.check_neverHalts c4511M c4511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4511t_closed)⟩
noncomputable def c4512M : Machine 4 := unpackMachine4 16677543237
noncomputable def c4512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd33c40f1c3c7cf1f333c0c3333c3000c3030c033c31
noncomputable def c4512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe0ffb3fefffbc3e33f8ff20fcb3f2ffcbcfe
noncomputable def c4512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4512tl c4512tr
noncomputable def c4512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4512t⟩
theorem c4512tl_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tl.values = true := by
  decide +kernel
theorem c4512tr_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tr.values = true := by
  decide +kernel
theorem c4512t_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4512tl c4512tr (by decide +kernel) c4512tl_closed c4512tr_closed
noncomputable def c4512 : VerifiedNonhalting4 := ⟨c4512M,
  GhostNGram.check_neverHalts c4512M c4512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4512t_closed)⟩
noncomputable def c4513M : Machine 4 := unpackMachine4 16677543337
noncomputable def c4513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff33fbcfe0fc8cfdf3f7c3e03c7c0cf0c400c00c3c303033c3d
noncomputable def c4513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4513t⟩
theorem c4513t_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513t.values = true := by
  decide +kernel
noncomputable def c4513 : VerifiedNonhalting4 := ⟨c4513M,
  GhostNGram.check_neverHalts c4513M c4513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4513t_closed)⟩
noncomputable def c4514M : Machine 4 := unpackMachine4 16677543357
noncomputable def c4514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8cfff0fbcfd0fc8cfef0f40f130f7c0c00c3c30f0c4cfd
noncomputable def c4514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4514t⟩
theorem c4514t_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514t.values = true := by
  decide +kernel
noncomputable def c4514 : VerifiedNonhalting4 := ⟨c4514M,
  GhostNGram.check_neverHalts c4514M c4514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4514t_closed)⟩
noncomputable def c4515M : Machine 4 := unpackMachine4 16677543377
noncomputable def c4515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8cfff0f83f230f8cfe33f40f1f0f7c0c00c3c30f0c7cfd
noncomputable def c4515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4515t⟩
theorem c4515t_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515t.values = true := by
  decide +kernel
noncomputable def c4515 : VerifiedNonhalting4 := ⟨c4515M,
  GhostNGram.check_neverHalts c4515M c4515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4515t_closed)⟩
noncomputable def c4516M : Machine 4 := unpackMachine4 16677543437
noncomputable def c4516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4516t⟩
theorem c4516t_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516t.values = true := by
  decide +kernel
noncomputable def c4516 : VerifiedNonhalting4 := ⟨c4516M,
  GhostNGram.check_neverHalts c4516M c4516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4516t_closed)⟩
noncomputable def c4517M : Machine 4 := unpackMachine4 16677543457
noncomputable def c4517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4517t⟩
theorem c4517t_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517t.values = true := by
  decide +kernel
noncomputable def c4517 : VerifiedNonhalting4 := ⟨c4517M,
  GhostNGram.check_neverHalts c4517M c4517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4517t_closed)⟩
noncomputable def c4518M : Machine 4 := unpackMachine4 16677543537
noncomputable def c4518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cff0fcbc3ef0f4cfdf3f4cfe
noncomputable def c4518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4518tl c4518tr
noncomputable def c4518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4518t⟩
theorem c4518tl_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tl.values = true := by
  decide +kernel
theorem c4518tr_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tr.values = true := by
  decide +kernel
theorem c4518t_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4518tl c4518tr (by decide +kernel) c4518tl_closed c4518tr_closed
noncomputable def c4518 : VerifiedNonhalting4 := ⟨c4518M,
  GhostNGram.check_neverHalts c4518M c4518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4518t_closed)⟩
noncomputable def c4519M : Machine 4 := unpackMachine4 16677543557
noncomputable def c4519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4519t⟩
theorem c4519t_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519t.values = true := by
  decide +kernel
noncomputable def c4519 : VerifiedNonhalting4 := ⟨c4519M,
  GhostNGram.check_neverHalts c4519M c4519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4519t_closed)⟩
noncomputable def c4520M : Machine 4 := unpackMachine4 16677543577
noncomputable def c4520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4520t⟩
theorem c4520t_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520t.values = true := by
  decide +kernel
noncomputable def c4520 : VerifiedNonhalting4 := ⟨c4520M,
  GhostNGram.check_neverHalts c4520M c4520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4520t_closed)⟩
noncomputable def c4521M : Machine 4 := unpackMachine4 16677543597
noncomputable def c4521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f83f2f0fbcfe33f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c4521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4521t⟩
theorem c4521t_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521t.values = true := by
  decide +kernel
noncomputable def c4521 : VerifiedNonhalting4 := ⟨c4521M,
  GhostNGram.check_neverHalts c4521M c4521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4521t_closed)⟩
noncomputable def c4522M : Machine 4 := unpackMachine4 16677551217
noncomputable def c4522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0f8cfd00c3c3003c7cfd
noncomputable def c4522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4522t⟩
theorem c4522t_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522t.values = true := by
  decide +kernel
noncomputable def c4522 : VerifiedNonhalting4 := ⟨c4522M,
  GhostNGram.check_neverHalts c4522M c4522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4522t_closed)⟩
noncomputable def c4523M : Machine 4 := unpackMachine4 16805559217
noncomputable def c4523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0fbcf20fcbc03f0c8cfdf3f703100c3c3003c4cf2
noncomputable def c4523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4523t⟩
theorem c4523t_closed : every (GhostNGram.checkLocal c4523M c4523S 1) c4523t.values = true := by
  decide +kernel
noncomputable def c4523 : VerifiedNonhalting4 := ⟨c4523M,
  GhostNGram.check_neverHalts c4523M c4523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4523t_closed)⟩
noncomputable def c4524M : Machine 4 := unpackMachine4 16869559217
noncomputable def c4524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f7032f0cb0f100c3c3003c4cfd
noncomputable def c4524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc033fcbff2f0fbc03
noncomputable def c4524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4524tl c4524tr
noncomputable def c4524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4524t⟩
theorem c4524tl_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tl.values = true := by
  decide +kernel
theorem c4524tr_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tr.values = true := by
  decide +kernel
theorem c4524t_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4524tl c4524tr (by decide +kernel) c4524tl_closed c4524tr_closed
noncomputable def c4524 : VerifiedNonhalting4 := ⟨c4524M,
  GhostNGram.check_neverHalts c4524M c4524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4524t_closed)⟩
noncomputable def c4525M : Machine 4 := unpackMachine4 16933559217
noncomputable def c4525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3f7c320fcb0f100c3c3003c4cfd
noncomputable def c4525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff003ffcbc3e000fc03
noncomputable def c4525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4525tl c4525tr
noncomputable def c4525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4525t⟩
theorem c4525tl_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525tl.values = true := by
  decide +kernel
theorem c4525tr_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525tr.values = true := by
  decide +kernel
theorem c4525t_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4525tl c4525tr (by decide +kernel) c4525tl_closed c4525tr_closed
noncomputable def c4525 : VerifiedNonhalting4 := ⟨c4525M,
  GhostNGram.check_neverHalts c4525M c4525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4525t_closed)⟩
noncomputable def c4526M : Machine 4 := unpackMachine4 17125559217
noncomputable def c4526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc3ef0c83f2f00fc3d33f40f100c3c3030f7cfd
noncomputable def c4526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4526t⟩
theorem c4526t_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526t.values = true := by
  decide +kernel
noncomputable def c4526 : VerifiedNonhalting4 := ⟨c4526M,
  GhostNGram.check_neverHalts c4526M c4526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4526t_closed)⟩
noncomputable def c4527M : Machine 4 := unpackMachine4 17189559217
noncomputable def c4527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff30fbc3ef00fcfdf0c80f100c3c3033f43f2
noncomputable def c4527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4527t⟩
theorem c4527t_closed : every (GhostNGram.checkLocal c4527M c4527S 1) c4527t.values = true := by
  decide +kernel
noncomputable def c4527 : VerifiedNonhalting4 := ⟨c4527M,
  GhostNGram.check_neverHalts c4527M c4527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4527t_closed)⟩
noncomputable def c4528M : Machine 4 := unpackMachine4 17253559217
noncomputable def c4528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0fbc0330ffcfdf0c80f100c3c3033f43f2
noncomputable def c4528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4528t⟩
theorem c4528t_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528t.values = true := by
  decide +kernel
noncomputable def c4528 : VerifiedNonhalting4 := ⟨c4528M,
  GhostNGram.check_neverHalts c4528M c4528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4528t_closed)⟩
noncomputable def c4529M : Machine 4 := unpackMachine4 17381559217
noncomputable def c4529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4529t⟩
theorem c4529t_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529t.values = true := by
  decide +kernel
noncomputable def c4529 : VerifiedNonhalting4 := ⟨c4529M,
  GhostNGram.check_neverHalts c4529M c4529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4529t_closed)⟩
noncomputable def c4530M : Machine 4 := unpackMachine4 17509559217
noncomputable def c4530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4530t⟩
theorem c4530t_closed : every (GhostNGram.checkLocal c4530M c4530S 1) c4530t.values = true := by
  decide +kernel
noncomputable def c4530 : VerifiedNonhalting4 := ⟨c4530M,
  GhostNGram.check_neverHalts c4530M c4530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4530t_closed)⟩
noncomputable def c4531M : Machine 4 := unpackMachine4 17573559217
noncomputable def c4531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4531t⟩
theorem c4531t_closed : every (GhostNGram.checkLocal c4531M c4531S 1) c4531t.values = true := by
  decide +kernel
noncomputable def c4531 : VerifiedNonhalting4 := ⟨c4531M,
  GhostNGram.check_neverHalts c4531M c4531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4531t_closed)⟩
noncomputable def c4532M : Machine 4 := unpackMachine4 17765559217
noncomputable def c4532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4532t⟩
theorem c4532t_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532t.values = true := by
  decide +kernel
noncomputable def c4532 : VerifiedNonhalting4 := ⟨c4532M,
  GhostNGram.check_neverHalts c4532M c4532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4532t_closed)⟩
noncomputable def c4533M : Machine 4 := unpackMachine4 17893559217
noncomputable def c4533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfdf0c80f100c3c3033f43f2
noncomputable def c4533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4533t⟩
theorem c4533t_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533t.values = true := by
  decide +kernel
noncomputable def c4533 : VerifiedNonhalting4 := ⟨c4533M,
  GhostNGram.check_neverHalts c4533M c4533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4533t_closed)⟩
noncomputable def c4534M : Machine 4 := unpackMachine4 16677575237
noncomputable def c4534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73cc3f33fcc03330cc00c3c3000303cc
noncomputable def c4534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffcbc3e33ff3f233f7cfd0fc8ff2
noncomputable def c4534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4534tl c4534tr
noncomputable def c4534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4534t⟩
theorem c4534tl_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534tl.values = true := by
  decide +kernel
theorem c4534tr_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534tr.values = true := by
  decide +kernel
theorem c4534t_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4534tl c4534tr (by decide +kernel) c4534tl_closed c4534tr_closed
noncomputable def c4534 : VerifiedNonhalting4 := ⟨c4534M,
  GhostNGram.check_neverHalts c4534M c4534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4534t_closed)⟩
noncomputable def c4535M : Machine 4 := unpackMachine4 16677575257
noncomputable def c4535tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000da8ca0400380736e03bd639b6150ef5b66d854000e96cdb80003a5b7c3c3bd639a5b000004db518000000000600ef58000180000e01df0f0ef5b6696c0
noncomputable def c4535tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38003797000eda8de5c077800058e00000194e08000546538201df36d5639eb825b34b501f0000e774077cd2dbad0000d9b6a740778003bad7ae001cd2d407c4d2d9dd
noncomputable def c4535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15129245) c4535tl c4535tr
noncomputable def c4535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136d52d980736cda39b6696b6691cd2da8c0018000), (unpackWindows 4 3 5 0x1de77ac0038000), c4535t⟩
theorem c4535tl_closed : every (GhostNGram.checkLocal c4535M c4535S 2) c4535tl.values = true := by
  decide +kernel
theorem c4535tr_closed : every (GhostNGram.checkLocal c4535M c4535S 2) c4535tr.values = true := by
  decide +kernel
theorem c4535t_closed : every (GhostNGram.checkLocal c4535M c4535S 2) c4535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15129245) c4535tl c4535tr (by decide +kernel) c4535tl_closed c4535tr_closed
noncomputable def c4535 : VerifiedNonhalting4 := ⟨c4535M,
  GhostNGram.check_neverHalts c4535M c4535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4535t_closed)⟩
noncomputable def c4536M : Machine 4 := unpackMachine4 16677575297
noncomputable def c4536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdcf30fcc00c3c300f33fcc
noncomputable def c4536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3ecfc8ff2ffcbc3e
noncomputable def c4536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4536tl c4536tr
noncomputable def c4536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4536t⟩
theorem c4536tl_closed : every (GhostNGram.checkLocal c4536M c4536S 1) c4536tl.values = true := by
  decide +kernel
theorem c4536tr_closed : every (GhostNGram.checkLocal c4536M c4536S 1) c4536tr.values = true := by
  decide +kernel
theorem c4536t_closed : every (GhostNGram.checkLocal c4536M c4536S 1) c4536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4536tl c4536tr (by decide +kernel) c4536tl_closed c4536tr_closed
noncomputable def c4536 : VerifiedNonhalting4 := ⟨c4536M,
  GhostNGram.check_neverHalts c4536M c4536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4536t_closed)⟩
noncomputable def c4537M : Machine 4 := unpackMachine4 16677575337
noncomputable def c4537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303cc3c33c0c0c33f0c0033cf0ffc033000c3c30fcc0c0c
noncomputable def c4537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff8ffdfff4cfdff300f1f3f43f2
noncomputable def c4537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4537tl c4537tr
noncomputable def c4537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4537t⟩
theorem c4537tl_closed : every (GhostNGram.checkLocal c4537M c4537S 1) c4537tl.values = true := by
  decide +kernel
theorem c4537tr_closed : every (GhostNGram.checkLocal c4537M c4537S 1) c4537tr.values = true := by
  decide +kernel
theorem c4537t_closed : every (GhostNGram.checkLocal c4537M c4537S 1) c4537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4537tl c4537tr (by decide +kernel) c4537tl_closed c4537tr_closed
noncomputable def c4537 : VerifiedNonhalting4 := ⟨c4537M,
  GhostNGram.check_neverHalts c4537M c4537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4537t_closed)⟩
noncomputable def c4538M : Machine 4 := unpackMachine4 16677575357
noncomputable def c4538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c4538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc7f3cc0ff33ffcc0f333fcccffc3030ccfc33033cc
noncomputable def c4538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c4538tll c4538tlr
noncomputable def c4538trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f203fc8fcfd3cff4fffd03cf4ff3d3f0f4033d3ccf4f0fd
noncomputable def c4538trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcfffe0c3fc3cff3c3f8fcfe3f0f8f33e3fcf8f3fe
noncomputable def c4538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c4538trl c4538trr
noncomputable def c4538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c4538tl c4538tr
noncomputable def c4538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4538t⟩
theorem c4538tll_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538tll.values = true := by
  decide +kernel
theorem c4538tlr_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538tlr.values = true := by
  decide +kernel
theorem c4538tl_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c4538tll c4538tlr (by decide +kernel) c4538tll_closed c4538tlr_closed
theorem c4538trl_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538trl.values = true := by
  decide +kernel
theorem c4538trr_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538trr.values = true := by
  decide +kernel
theorem c4538tr_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c4538trl c4538trr (by decide +kernel) c4538trl_closed c4538trr_closed
theorem c4538t_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c4538tl c4538tr (by decide +kernel) c4538tl_closed c4538tr_closed
noncomputable def c4538 : VerifiedNonhalting4 := ⟨c4538M,
  GhostNGram.check_neverHalts c4538M c4538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4538t_closed)⟩
noncomputable def c4539M : Machine 4 := unpackMachine4 16677575377
noncomputable def c4539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc7ffcc003c7f3ccfc33033cc0ff33fff003fc03ff00cfc00030fc0c3f0f0fcfc3f00c
noncomputable def c4539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33ff3cff8ff3e3c3f8fffe3ccf80ff23c0f8fffd3cff40ffd00fc80f3e
noncomputable def c4539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c4539tl c4539tr
noncomputable def c4539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4539t⟩
theorem c4539tl_closed : every (GhostNGram.checkLocal c4539M c4539S 2) c4539tl.values = true := by
  decide +kernel
theorem c4539tr_closed : every (GhostNGram.checkLocal c4539M c4539S 2) c4539tr.values = true := by
  decide +kernel
theorem c4539t_closed : every (GhostNGram.checkLocal c4539M c4539S 2) c4539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c4539tl c4539tr (by decide +kernel) c4539tl_closed c4539tr_closed
noncomputable def c4539 : VerifiedNonhalting4 := ⟨c4539M,
  GhostNGram.check_neverHalts c4539M c4539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4539t_closed)⟩
noncomputable def c4540M : Machine 4 := unpackMachine4 16677575397
noncomputable def c4540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8f0fdfc3f403f23cf33f3cc000c3f0300cf3000f1
noncomputable def c4540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3ffff3f0c3fcf0ff03cfc3f3ffcfc8f03efc0f8ff3f
noncomputable def c4540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4540tl c4540tr
noncomputable def c4540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4540t⟩
theorem c4540tl_closed : every (GhostNGram.checkLocal c4540M c4540S 2) c4540tl.values = true := by
  decide +kernel
theorem c4540tr_closed : every (GhostNGram.checkLocal c4540M c4540S 2) c4540tr.values = true := by
  decide +kernel
theorem c4540t_closed : every (GhostNGram.checkLocal c4540M c4540S 2) c4540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4540tl c4540tr (by decide +kernel) c4540tl_closed c4540tr_closed
noncomputable def c4540 : VerifiedNonhalting4 := ⟨c4540M,
  GhostNGram.check_neverHalts c4540M c4540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4540t_closed)⟩
noncomputable def c4541M : Machine 4 := unpackMachine4 16677575437
noncomputable def c4541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4541t⟩
theorem c4541t_closed : every (GhostNGram.checkLocal c4541M c4541S 1) c4541t.values = true := by
  decide +kernel
noncomputable def c4541 : VerifiedNonhalting4 := ⟨c4541M,
  GhostNGram.check_neverHalts c4541M c4541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4541t_closed)⟩
noncomputable def c4542M : Machine 4 := unpackMachine4 16677575457
noncomputable def c4542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33fccfdf3f43f23ff3ffc00c3c300ff00f1
noncomputable def c4542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4542t⟩
theorem c4542t_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542t.values = true := by
  decide +kernel
noncomputable def c4542 : VerifiedNonhalting4 := ⟨c4542M,
  GhostNGram.check_neverHalts c4542M c4542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4542t_closed)⟩
noncomputable def c4543M : Machine 4 := unpackMachine4 16677575497
noncomputable def c4543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f43f2f0fbffc03c43fc00c3c303ff0cfd
noncomputable def c4543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4543t⟩
theorem c4543t_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543t.values = true := by
  decide +kernel
noncomputable def c4543 : VerifiedNonhalting4 := ⟨c4543M,
  GhostNGram.check_neverHalts c4543M c4543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4543t_closed)⟩
noncomputable def c4544M : Machine 4 := unpackMachine4 16677575537
noncomputable def c4544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33fc3f20fc4cfdf3f7c3e
noncomputable def c4544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4544tl c4544tr
noncomputable def c4544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4544t⟩
theorem c4544tl_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544tl.values = true := by
  decide +kernel
theorem c4544tr_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544tr.values = true := by
  decide +kernel
theorem c4544t_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4544tl c4544tr (by decide +kernel) c4544tl_closed c4544tr_closed
noncomputable def c4544 : VerifiedNonhalting4 := ⟨c4544M,
  GhostNGram.check_neverHalts c4544M c4544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4544t_closed)⟩
noncomputable def c4545M : Machine 4 := unpackMachine4 16677575557
noncomputable def c4545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c4545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cfffff43f2f3f43fd3ff7c3e
noncomputable def c4545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4545tl c4545tr
noncomputable def c4545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4545t⟩
theorem c4545tl_closed : every (GhostNGram.checkLocal c4545M c4545S 1) c4545tl.values = true := by
  decide +kernel
theorem c4545tr_closed : every (GhostNGram.checkLocal c4545M c4545S 1) c4545tr.values = true := by
  decide +kernel
theorem c4545t_closed : every (GhostNGram.checkLocal c4545M c4545S 1) c4545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4545tl c4545tr (by decide +kernel) c4545tl_closed c4545tr_closed
noncomputable def c4545 : VerifiedNonhalting4 := ⟨c4545M,
  GhostNGram.check_neverHalts c4545M c4545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4545t_closed)⟩
noncomputable def c4546M : Machine 4 := unpackMachine4 16677575577
noncomputable def c4546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c4546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33ffcfe0fcbc3e33f83fe
noncomputable def c4546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4546tl c4546tr
noncomputable def c4546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4546t⟩
theorem c4546tl_closed : every (GhostNGram.checkLocal c4546M c4546S 1) c4546tl.values = true := by
  decide +kernel
theorem c4546tr_closed : every (GhostNGram.checkLocal c4546M c4546S 1) c4546tr.values = true := by
  decide +kernel
theorem c4546t_closed : every (GhostNGram.checkLocal c4546M c4546S 1) c4546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4546tl c4546tr (by decide +kernel) c4546tl_closed c4546tr_closed
noncomputable def c4546 : VerifiedNonhalting4 := ⟨c4546M,
  GhostNGram.check_neverHalts c4546M c4546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4546t_closed)⟩
noncomputable def c4547M : Machine 4 := unpackMachine4 16677575597
noncomputable def c4547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fbf03efc3f400f13c3f403f23cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c4547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fc30ff3c3fcf3fefc3f833fefcff833ff
noncomputable def c4547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c4547tl c4547tr
noncomputable def c4547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4547t⟩
theorem c4547tl_closed : every (GhostNGram.checkLocal c4547M c4547S 2) c4547tl.values = true := by
  decide +kernel
theorem c4547tr_closed : every (GhostNGram.checkLocal c4547M c4547S 2) c4547tr.values = true := by
  decide +kernel
theorem c4547t_closed : every (GhostNGram.checkLocal c4547M c4547S 2) c4547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c4547tl c4547tr (by decide +kernel) c4547tl_closed c4547tr_closed
noncomputable def c4547 : VerifiedNonhalting4 := ⟨c4547M,
  GhostNGram.check_neverHalts c4547M c4547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4547t_closed)⟩
noncomputable def c4548M : Machine 4 := unpackMachine4 16677583237
noncomputable def c4548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc003300c00c3030f0c3c0c
noncomputable def c4548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1cf30fccff30cf1
noncomputable def c4548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c4548tll c4548tlr
noncomputable def c4548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c4548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffef3f83fecffbffe
noncomputable def c4548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4548trl c4548trr
noncomputable def c4548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4548tl c4548tr
noncomputable def c4548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4548t⟩
theorem c4548tll_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548tll.values = true := by
  decide +kernel
theorem c4548tlr_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548tlr.values = true := by
  decide +kernel
theorem c4548tl_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c4548tll c4548tlr (by decide +kernel) c4548tll_closed c4548tlr_closed
theorem c4548trl_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548trl.values = true := by
  decide +kernel
theorem c4548trr_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548trr.values = true := by
  decide +kernel
theorem c4548tr_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4548trl c4548trr (by decide +kernel) c4548trl_closed c4548trr_closed
theorem c4548t_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4548tl c4548tr (by decide +kernel) c4548tl_closed c4548tr_closed
noncomputable def c4548 : VerifiedNonhalting4 := ⟨c4548M,
  GhostNGram.check_neverHalts c4548M c4548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4548t_closed)⟩
noncomputable def c4549M : Machine 4 := unpackMachine4 16677583257
noncomputable def c4549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe01e7af40000f3db9d01de000f294efd80735b13bea01e61d0000000328100000000600ef480001803bf601cd8b000067b7281
noncomputable def c4549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf9edde5c0778f3dade01de39af7b800380037970001db94e08077800048e7ed8000e735f5800039e500000194e080778e6bdd6
noncomputable def c4549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029316228545) c4549tl c4549tr
noncomputable def c4549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x79e8079cf6e01cc0018000), (unpackWindows 5 3 5 0x1dfb3bea03bc0038000), c4549t⟩
theorem c4549tl_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549tl.values = true := by
  decide +kernel
theorem c4549tr_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549tr.values = true := by
  decide +kernel
theorem c4549t_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029316228545) c4549tl c4549tr (by decide +kernel) c4549tl_closed c4549tr_closed
noncomputable def c4549 : VerifiedNonhalting4 := ⟨c4549M,
  GhostNGram.check_neverHalts c4549M c4549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4549t_closed)⟩
noncomputable def c4550M : Machine 4 := unpackMachine4 16677583337
noncomputable def c4550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c4550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffcfbcfefffbffd0fc83fd33f7cfd3ff7c3e
noncomputable def c4550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4550tl c4550tr
noncomputable def c4550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4550t⟩
theorem c4550tl_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550tl.values = true := by
  decide +kernel
theorem c4550tr_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550tr.values = true := by
  decide +kernel
theorem c4550t_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4550tl c4550tr (by decide +kernel) c4550tl_closed c4550tr_closed
noncomputable def c4550 : VerifiedNonhalting4 := ⟨c4550M,
  GhostNGram.check_neverHalts c4550M c4550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4550t_closed)⟩
noncomputable def c4551M : Machine 4 := unpackMachine4 16677583357
noncomputable def c4551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d0fc7fcc03c4c3dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c4551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff8ffdfff7cfd03f4cfd0ff43f2
noncomputable def c4551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c4551tl c4551tr
noncomputable def c4551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4551t⟩
theorem c4551tl_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tl.values = true := by
  decide +kernel
theorem c4551tr_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tr.values = true := by
  decide +kernel
theorem c4551t_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c4551tl c4551tr (by decide +kernel) c4551tl_closed c4551tr_closed
noncomputable def c4551 : VerifiedNonhalting4 := ⟨c4551M,
  GhostNGram.check_neverHalts c4551M c4551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4551t_closed)⟩
noncomputable def c4552M : Machine 4 := unpackMachine4 16677583377
noncomputable def c4552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7fcc03c43f1ffc3c0c00c3c30f3c3ccc
noncomputable def c4552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffff3ef3fbffe30fbc3e3ff7ffd0fc8f3e
noncomputable def c4552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4552tl c4552tr
noncomputable def c4552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4552t⟩
theorem c4552tl_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552tl.values = true := by
  decide +kernel
theorem c4552tr_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552tr.values = true := by
  decide +kernel
theorem c4552t_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4552tl c4552tr (by decide +kernel) c4552tl_closed c4552tr_closed
noncomputable def c4552 : VerifiedNonhalting4 := ⟨c4552M,
  GhostNGram.check_neverHalts c4552M c4552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4552t_closed)⟩
noncomputable def c4553M : Machine 4 := unpackMachine4 16677583397
noncomputable def c4553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x577ba9d01da000ee940006f752810000000ca040005f7528100003beea75738807776c3b63baeddb1734800018000000000600ed480001803b6201dddb1738eebb76c
noncomputable def c4553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1db7dd77972b9df75de59e5601df735b95eebbdcd9e57baef7340038077db5000fbaef6d4edcd77baad3b723beeab573c8efbaad5cf35deeab5b958077dcd
noncomputable def c4553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485768629157) c4553tll c4553tlr
noncomputable def c4553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76d77b8d6cae75dee3580768efb8d63b73baed6e973ceebb5bacae63bee35b2b9800048e3b7201dd6e80006ea5382cae7bdd7794000006538201da000123973c80775ba
noncomputable def c4553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e57bdd67be795ef759ef9e56000e77db95df759ef9e577dd67bc076d76ecc7cae75dbb31c0768eeecc7000f7dd5a5c003ef75697cae63bbb31db9580039df
noncomputable def c4553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538071) c4553trl c4553trr
noncomputable def c4553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31926476261) c4553tl c4553tr
noncomputable def c4553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaef63bef75d8077deeb7dd40018000), (unpackWindows 8 3 5 0x5cf276e72b980ed9e56dcac0038000), c4553t⟩
theorem c4553tll_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tll.values = true := by
  decide +kernel
theorem c4553tlr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tlr.values = true := by
  decide +kernel
theorem c4553tl_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485768629157) c4553tll c4553tlr (by decide +kernel) c4553tll_closed c4553tlr_closed
theorem c4553trl_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trl.values = true := by
  decide +kernel
theorem c4553trr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trr.values = true := by
  decide +kernel
theorem c4553tr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538071) c4553trl c4553trr (by decide +kernel) c4553trl_closed c4553trr_closed
theorem c4553t_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31926476261) c4553tl c4553tr (by decide +kernel) c4553tl_closed c4553tr_closed
noncomputable def c4553 : VerifiedNonhalting4 := ⟨c4553M,
  GhostNGram.check_neverHalts c4553M c4553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4553t_closed)⟩
noncomputable def c4554M : Machine 4 := unpackMachine4 16677583437
noncomputable def c4554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c4554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e3ff7ffd0fcbcfe
noncomputable def c4554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4554tl c4554tr
noncomputable def c4554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4554t⟩
theorem c4554tl_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tl.values = true := by
  decide +kernel
theorem c4554tr_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tr.values = true := by
  decide +kernel
theorem c4554t_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4554tl c4554tr (by decide +kernel) c4554tl_closed c4554tr_closed
noncomputable def c4554 : VerifiedNonhalting4 := ⟨c4554M,
  GhostNGram.check_neverHalts c4554M c4554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4554t_closed)⟩
noncomputable def c4555M : Machine 4 := unpackMachine4 16677583457
noncomputable def c4555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3df3f3ffc00c3c30f0f3c31
noncomputable def c4555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cff0fcbc3e0ff4ffdfff4cfe
noncomputable def c4555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4555tl c4555tr
noncomputable def c4555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4555t⟩
theorem c4555tl_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tl.values = true := by
  decide +kernel
theorem c4555tr_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tr.values = true := by
  decide +kernel
theorem c4555t_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4555tl c4555tr (by decide +kernel) c4555tl_closed c4555tr_closed
noncomputable def c4555 : VerifiedNonhalting4 := ⟨c4555M,
  GhostNGram.check_neverHalts c4555M c4555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4555t_closed)⟩
noncomputable def c4556M : Machine 4 := unpackMachine4 16677583497
noncomputable def c4556tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5f352813b6395ddf91f38e5777e40000000ca04ed880777e400000000600ed480001807cd20000601f3880777e4
noncomputable def c4556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f38aef95bd3b623be56f5f388ef95bd3b62bbe56f40038077cb50000bbe6a740768003ba58be6000ee94003e577cb5
noncomputable def c4556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15702685) c4556tll c4556tlr
noncomputable def c4556trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f9800048e00000194e0800066a538201da0001239b17e577ccd8be77caef15b178077ccd9c5e01df336717e577ccd
noncomputable def c4556trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2717df2b9df6c5e000e77e71780039df6c5f7cae77c00380036978be6bbe62b80768ef98d601dabbe6358003df35697
noncomputable def c4556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403452557486) c4556trl c4556trr
noncomputable def c4556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31909395397) c4556tl c4556tr
noncomputable def c4556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5df23be72bb8077be6b7cac0018000), (unpackWindows 8 3 5 0x8be6f9c4ed8ce2f6c5e03b40038000), c4556t⟩
theorem c4556tll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tll.values = true := by
  decide +kernel
theorem c4556tlr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlr.values = true := by
  decide +kernel
theorem c4556tl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15702685) c4556tll c4556tlr (by decide +kernel) c4556tll_closed c4556tlr_closed
theorem c4556trl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trl.values = true := by
  decide +kernel
theorem c4556trr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trr.values = true := by
  decide +kernel
theorem c4556tr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403452557486) c4556trl c4556trr (by decide +kernel) c4556trl_closed c4556trr_closed
theorem c4556t_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31909395397) c4556tl c4556tr (by decide +kernel) c4556tl_closed c4556tr_closed
noncomputable def c4556 : VerifiedNonhalting4 := ⟨c4556M,
  GhostNGram.check_neverHalts c4556M c4556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4556t_closed)⟩
noncomputable def c4557M : Machine 4 := unpackMachine4 16677583537
noncomputable def c4557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cfffff43f2f3f43fd3ff7c3e
noncomputable def c4557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4557tl c4557tr
noncomputable def c4557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4557t⟩
theorem c4557tl_closed : every (GhostNGram.checkLocal c4557M c4557S 1) c4557tl.values = true := by
  decide +kernel
theorem c4557tr_closed : every (GhostNGram.checkLocal c4557M c4557S 1) c4557tr.values = true := by
  decide +kernel
theorem c4557t_closed : every (GhostNGram.checkLocal c4557M c4557S 1) c4557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4557tl c4557tr (by decide +kernel) c4557tl_closed c4557tr_closed
noncomputable def c4557 : VerifiedNonhalting4 := ⟨c4557M,
  GhostNGram.check_neverHalts c4557M c4557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4557t_closed)⟩
noncomputable def c4558M : Machine 4 := unpackMachine4 16677583557
noncomputable def c4558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c4558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e3ff7ffd0fcbcfe
noncomputable def c4558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4558tl c4558tr
noncomputable def c4558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4558t⟩
theorem c4558tl_closed : every (GhostNGram.checkLocal c4558M c4558S 1) c4558tl.values = true := by
  decide +kernel
theorem c4558tr_closed : every (GhostNGram.checkLocal c4558M c4558S 1) c4558tr.values = true := by
  decide +kernel
theorem c4558t_closed : every (GhostNGram.checkLocal c4558M c4558S 1) c4558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4558tl c4558tr (by decide +kernel) c4558tl_closed c4558tr_closed
noncomputable def c4558 : VerifiedNonhalting4 := ⟨c4558M,
  GhostNGram.check_neverHalts c4558M c4558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4558t_closed)⟩
noncomputable def c4559M : Machine 4 := unpackMachine4 16677583577
noncomputable def c4559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c4559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33fccfefff43f2f0fbcfe
noncomputable def c4559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4559tl c4559tr
noncomputable def c4559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4559t⟩
theorem c4559tl_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tl.values = true := by
  decide +kernel
theorem c4559tr_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tr.values = true := by
  decide +kernel
theorem c4559t_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4559tl c4559tr (by decide +kernel) c4559tl_closed c4559tr_closed
noncomputable def c4559 : VerifiedNonhalting4 := ⟨c4559M,
  GhostNGram.check_neverHalts c4559M c4559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4559t_closed)⟩
noncomputable def c4560M : Machine 4 := unpackMachine4 16677583597
noncomputable def c4560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c4560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfefff43f2f0fbffe
noncomputable def c4560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4560tl c4560tr
noncomputable def c4560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4560t⟩
theorem c4560tl_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tl.values = true := by
  decide +kernel
theorem c4560tr_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tr.values = true := by
  decide +kernel
theorem c4560t_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4560tl c4560tr (by decide +kernel) c4560tl_closed c4560tr_closed
noncomputable def c4560 : VerifiedNonhalting4 := ⟨c4560M,
  GhostNGram.check_neverHalts c4560M c4560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4560t_closed)⟩
noncomputable def c4561M : Machine 4 := unpackMachine4 16677591237
noncomputable def c4561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133f7cfd3333ccc00c3c30c0300f1
noncomputable def c4561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fe3fcbff2f0fb3fe
noncomputable def c4561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4561tl c4561tr
noncomputable def c4561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4561t⟩
theorem c4561tl_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561tl.values = true := by
  decide +kernel
theorem c4561tr_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561tr.values = true := by
  decide +kernel
theorem c4561t_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4561tl c4561tr (by decide +kernel) c4561tl_closed c4561tr_closed
noncomputable def c4561 : VerifiedNonhalting4 := ⟨c4561M,
  GhostNGram.check_neverHalts c4561M c4561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4561t_closed)⟩
noncomputable def c4562M : Machine 4 := unpackMachine4 16677591277
noncomputable def c4562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c4562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffec0fbc3ecfc8ff2ffc83fe
noncomputable def c4562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4562tl c4562tr
noncomputable def c4562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4562t⟩
theorem c4562tl_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562tl.values = true := by
  decide +kernel
theorem c4562tr_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562tr.values = true := by
  decide +kernel
theorem c4562t_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4562tl c4562tr (by decide +kernel) c4562tl_closed c4562tr_closed
noncomputable def c4562 : VerifiedNonhalting4 := ⟨c4562M,
  GhostNGram.check_neverHalts c4562M c4562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4562t_closed)⟩
noncomputable def c4563M : Machine 4 := unpackMachine4 16677591337
noncomputable def c4563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c4563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0fbffd0fcbcfd03c4cfd3ff7f3e
noncomputable def c4563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4563tl c4563tr
noncomputable def c4563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4563t⟩
theorem c4563tl_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563tl.values = true := by
  decide +kernel
theorem c4563tr_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563tr.values = true := by
  decide +kernel
theorem c4563t_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4563tl c4563tr (by decide +kernel) c4563tl_closed c4563tr_closed
noncomputable def c4563 : VerifiedNonhalting4 := ⟨c4563M,
  GhostNGram.check_neverHalts c4563M c4563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4563t_closed)⟩
noncomputable def c4564M : Machine 4 := unpackMachine4 16677591377
noncomputable def c4564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdff33ccc3f300f1f030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c4564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffe3cfbc3e0cf83f23ff7ffd30fbf3e
noncomputable def c4564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4564tl c4564tr
noncomputable def c4564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4564t⟩
theorem c4564tl_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564tl.values = true := by
  decide +kernel
theorem c4564tr_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564tr.values = true := by
  decide +kernel
theorem c4564t_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4564tl c4564tr (by decide +kernel) c4564tl_closed c4564tr_closed
noncomputable def c4564 : VerifiedNonhalting4 := ⟨c4564M,
  GhostNGram.check_neverHalts c4564M c4564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4564t_closed)⟩
noncomputable def c4565M : Machine 4 := unpackMachine4 16677591437
noncomputable def c4565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cff0ff83f2f0f8ffe33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c4565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4565t⟩
theorem c4565t_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565t.values = true := by
  decide +kernel
noncomputable def c4565 : VerifiedNonhalting4 := ⟨c4565M,
  GhostNGram.check_neverHalts c4565M c4565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4565t_closed)⟩
noncomputable def c4566M : Machine 4 := unpackMachine4 16677591457
noncomputable def c4566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c4566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcffefffbcfe0fcbc3e33f83fe
noncomputable def c4566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4566tl c4566tr
noncomputable def c4566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4566t⟩
theorem c4566tl_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tl.values = true := by
  decide +kernel
theorem c4566tr_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tr.values = true := by
  decide +kernel
theorem c4566t_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4566tl c4566tr (by decide +kernel) c4566tl_closed c4566tr_closed
noncomputable def c4566 : VerifiedNonhalting4 := ⟨c4566M,
  GhostNGram.check_neverHalts c4566M c4566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4566t_closed)⟩
noncomputable def c4567M : Machine 4 := unpackMachine4 16677591477
noncomputable def c4567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33fc3fe0fcbc3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c4567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4567t⟩
theorem c4567t_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567t.values = true := by
  decide +kernel
noncomputable def c4567 : VerifiedNonhalting4 := ⟨c4567M,
  GhostNGram.check_neverHalts c4567M c4567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4567t_closed)⟩
noncomputable def c4568M : Machine 4 := unpackMachine4 16677591537
noncomputable def c4568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cfff0fbcfe33f7cfd0fc83fe
noncomputable def c4568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4568tl c4568tr
noncomputable def c4568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4568t⟩
theorem c4568tl_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568tl.values = true := by
  decide +kernel
theorem c4568tr_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568tr.values = true := by
  decide +kernel
theorem c4568t_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4568tl c4568tr (by decide +kernel) c4568tl_closed c4568tr_closed
noncomputable def c4568 : VerifiedNonhalting4 := ⟨c4568M,
  GhostNGram.check_neverHalts c4568M c4568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4568t_closed)⟩
noncomputable def c4569M : Machine 4 := unpackMachine4 16677591557
noncomputable def c4569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c4569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cfff0fbcfe3ff7ffd0fc83fe
noncomputable def c4569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4569tl c4569tr
noncomputable def c4569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4569t⟩
theorem c4569tl_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569tl.values = true := by
  decide +kernel
theorem c4569tr_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569tr.values = true := by
  decide +kernel
theorem c4569t_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4569tl c4569tr (by decide +kernel) c4569tl_closed c4569tr_closed
noncomputable def c4569 : VerifiedNonhalting4 := ⟨c4569M,
  GhostNGram.check_neverHalts c4569M c4569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4569t_closed)⟩
noncomputable def c4570M : Machine 4 := unpackMachine4 16677591577
noncomputable def c4570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33fc3fe0fcbc3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c4570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4570t⟩
theorem c4570t_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570t.values = true := by
  decide +kernel
noncomputable def c4570 : VerifiedNonhalting4 := ⟨c4570M,
  GhostNGram.check_neverHalts c4570M c4570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4570t_closed)⟩
noncomputable def c4571M : Machine 4 := unpackMachine4 16677591597
noncomputable def c4571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c4571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffef3f83fe3ff8cff
noncomputable def c4571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4571tl c4571tr
noncomputable def c4571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4571t⟩
theorem c4571tl_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571tl.values = true := by
  decide +kernel
theorem c4571tr_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571tr.values = true := by
  decide +kernel
theorem c4571t_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4571tl c4571tr (by decide +kernel) c4571tl_closed c4571tr_closed
noncomputable def c4571 : VerifiedNonhalting4 := ⟨c4571M,
  GhostNGram.check_neverHalts c4571M c4571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4571t_closed)⟩
noncomputable def c4572M : Machine 4 := unpackMachine4 16677599237
noncomputable def c4572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3f43f2f3c70f133c4cfdf333c0c3333c3000c3030c0300f1
noncomputable def c4572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3ff83fecff8cfeffcbc3ef3fbffe
noncomputable def c4572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4572tl c4572tr
noncomputable def c4572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4572t⟩
theorem c4572tl_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572tl.values = true := by
  decide +kernel
theorem c4572tr_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572tr.values = true := by
  decide +kernel
theorem c4572t_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4572tl c4572tr (by decide +kernel) c4572tl_closed c4572tr_closed
noncomputable def c4572 : VerifiedNonhalting4 := ⟨c4572M,
  GhostNGram.check_neverHalts c4572M c4572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4572t_closed)⟩
noncomputable def c4573M : Machine 4 := unpackMachine4 16677599337
noncomputable def c4573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfef0f8cfe33ffcfd03c4cfd3030030f0c000cf0303f2
noncomputable def c4573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4573t⟩
theorem c4573t_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573t.values = true := by
  decide +kernel
noncomputable def c4573 : VerifiedNonhalting4 := ⟨c4573M,
  GhostNGram.check_neverHalts c4573M c4573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4573t_closed)⟩
noncomputable def c4574M : Machine 4 := unpackMachine4 16677599357
noncomputable def c4574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4cfdf3f40f100c3c30f030c3d
noncomputable def c4574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c4574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4574tl c4574tr
noncomputable def c4574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4574t⟩
theorem c4574tl_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tl.values = true := by
  decide +kernel
theorem c4574tr_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tr.values = true := by
  decide +kernel
theorem c4574t_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4574tl c4574tr (by decide +kernel) c4574tl_closed c4574tr_closed
noncomputable def c4574 : VerifiedNonhalting4 := ⟨c4574M,
  GhostNGram.check_neverHalts c4574M c4574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4574t_closed)⟩
noncomputable def c4575M : Machine 4 := unpackMachine4 16677599377
noncomputable def c4575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3fbc3e33f8cff0fc8cfdf3f7c0c00c3c3003c4c3e
noncomputable def c4575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4575t⟩
theorem c4575t_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575t.values = true := by
  decide +kernel
noncomputable def c4575 : VerifiedNonhalting4 := ⟨c4575M,
  GhostNGram.check_neverHalts c4575M c4575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4575t_closed)⟩
noncomputable def c4576M : Machine 4 := unpackMachine4 16677599437
noncomputable def c4576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83ff0fc8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c4576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4576t⟩
theorem c4576t_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576t.values = true := by
  decide +kernel
noncomputable def c4576 : VerifiedNonhalting4 := ⟨c4576M,
  GhostNGram.check_neverHalts c4576M c4576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4576t_closed)⟩
noncomputable def c4577M : Machine 4 := unpackMachine4 16677599457
noncomputable def c4577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3fbc3e33f8cfff3f40f133f7c3c00c3c30f0c43f2
noncomputable def c4577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4577t⟩
theorem c4577t_closed : every (GhostNGram.checkLocal c4577M c4577S 1) c4577t.values = true := by
  decide +kernel
noncomputable def c4577 : VerifiedNonhalting4 := ⟨c4577M,
  GhostNGram.check_neverHalts c4577M c4577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4577t_closed)⟩
noncomputable def c4578M : Machine 4 := unpackMachine4 16677599537
noncomputable def c4578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33fc3ff33fbcfef3f43f2f0f8ffe
noncomputable def c4578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4578tl c4578tr
noncomputable def c4578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4578t⟩
theorem c4578tl_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578tl.values = true := by
  decide +kernel
theorem c4578tr_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578tr.values = true := by
  decide +kernel
theorem c4578t_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4578tl c4578tr (by decide +kernel) c4578tl_closed c4578tr_closed
noncomputable def c4578 : VerifiedNonhalting4 := ⟨c4578M,
  GhostNGram.check_neverHalts c4578M c4578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4578t_closed)⟩
noncomputable def c4579M : Machine 4 := unpackMachine4 16677599557
noncomputable def c4579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83ff0fc8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c4579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4579t⟩
theorem c4579t_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579t.values = true := by
  decide +kernel
noncomputable def c4579 : VerifiedNonhalting4 := ⟨c4579M,
  GhostNGram.check_neverHalts c4579M c4579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4579t_closed)⟩
noncomputable def c4580M : Machine 4 := unpackMachine4 16677599577
noncomputable def c4580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83ff0fc8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c4580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4580t⟩
theorem c4580t_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580t.values = true := by
  decide +kernel
noncomputable def c4580 : VerifiedNonhalting4 := ⟨c4580M,
  GhostNGram.check_neverHalts c4580M c4580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4580t_closed)⟩
noncomputable def c4581M : Machine 4 := unpackMachine4 16677599597
noncomputable def c4581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcff0fc8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c4581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4581t⟩
theorem c4581t_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581t.values = true := by
  decide +kernel
noncomputable def c4581 : VerifiedNonhalting4 := ⟨c4581M,
  GhostNGram.check_neverHalts c4581M c4581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4581t_closed)⟩
noncomputable def c4582M : Machine 4 := unpackMachine4 16680655237
noncomputable def c4582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f2f3c7c0d33340f1c3c700c00c3030f0c4cf1
noncomputable def c4582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffe33fbcfe3fcbff2f0f83fe
noncomputable def c4582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4582tl c4582tr
noncomputable def c4582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4582t⟩
theorem c4582tl_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582tl.values = true := by
  decide +kernel
theorem c4582tr_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582tr.values = true := by
  decide +kernel
theorem c4582t_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4582tl c4582tr (by decide +kernel) c4582tl_closed c4582tr_closed
noncomputable def c4582 : VerifiedNonhalting4 := ⟨c4582M,
  GhostNGram.check_neverHalts c4582M c4582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4582t_closed)⟩
noncomputable def c4583M : Machine 4 := unpackMachine4 16680655337
noncomputable def c4583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f037c3103c4cf1f0c000c00c303030c300c
noncomputable def c4583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fe3ffbffef0f8cfe3337ccd0fcbcfe
noncomputable def c4583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4583tl c4583tr
noncomputable def c4583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4583t⟩
theorem c4583tl_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tl.values = true := by
  decide +kernel
theorem c4583tr_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tr.values = true := by
  decide +kernel
theorem c4583t_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4583tl c4583tr (by decide +kernel) c4583tl_closed c4583tr_closed
noncomputable def c4583 : VerifiedNonhalting4 := ⟨c4583M,
  GhostNGram.check_neverHalts c4583M c4583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4583t_closed)⟩
noncomputable def c4584M : Machine 4 := unpackMachine4 16680655357
noncomputable def c4584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0d30c7c3100c3030c0300f1
noncomputable def c4584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fe3ffbffe03f8cfef3343f2f0fbcfe
noncomputable def c4584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4584tl c4584tr
noncomputable def c4584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4584t⟩
theorem c4584tl_closed : every (GhostNGram.checkLocal c4584M c4584S 1) c4584tl.values = true := by
  decide +kernel
theorem c4584tr_closed : every (GhostNGram.checkLocal c4584M c4584S 1) c4584tr.values = true := by
  decide +kernel
theorem c4584t_closed : every (GhostNGram.checkLocal c4584M c4584S 1) c4584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4584tl c4584tr (by decide +kernel) c4584tl_closed c4584tr_closed
noncomputable def c4584 : VerifiedNonhalting4 := ⟨c4584M,
  GhostNGram.check_neverHalts c4584M c4584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4584t_closed)⟩
noncomputable def c4585M : Machine 4 := unpackMachine4 16680655437
noncomputable def c4585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf034cf1f3c40cd03c703cf0c4c3000c303000f30f1
noncomputable def c4585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe0ffb3fefffbc3e33f8ff20fcb3f2ffcbcfe
noncomputable def c4585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4585tl c4585tr
noncomputable def c4585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4585t⟩
theorem c4585tl_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tl.values = true := by
  decide +kernel
theorem c4585tr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tr.values = true := by
  decide +kernel
theorem c4585t_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4585tl c4585tr (by decide +kernel) c4585tl_closed c4585tr_closed
noncomputable def c4585 : VerifiedNonhalting4 := ⟨c4585M,
  GhostNGram.check_neverHalts c4585M c4585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4585t_closed)⟩
noncomputable def c4586M : Machine 4 := unpackMachine4 16680655457
noncomputable def c4586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343f2f037cf13034ccdc3c7c3103c703c00c303030c4cf1
noncomputable def c4586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe0ffb3fefffb0fe33fbc3e3fcbff203fbcfe
noncomputable def c4586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4586tl c4586tr
noncomputable def c4586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4586t⟩
theorem c4586tl_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586tl.values = true := by
  decide +kernel
theorem c4586tr_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586tr.values = true := by
  decide +kernel
theorem c4586t_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4586tl c4586tr (by decide +kernel) c4586tl_closed c4586tr_closed
noncomputable def c4586 : VerifiedNonhalting4 := ⟨c4586M,
  GhostNGram.check_neverHalts c4586M c4586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4586t_closed)⟩
noncomputable def c4587M : Machine 4 := unpackMachine4 16680655537
noncomputable def c4587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c73fcc3f03fcf0c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c4587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cff0ff8cfef3f8ffe0fc8fcdff37ccdf034ccd0f37c3e
noncomputable def c4587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4587tl c4587tr
noncomputable def c4587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4587t⟩
theorem c4587tl_closed : every (GhostNGram.checkLocal c4587M c4587S 1) c4587tl.values = true := by
  decide +kernel
theorem c4587tr_closed : every (GhostNGram.checkLocal c4587M c4587S 1) c4587tr.values = true := by
  decide +kernel
theorem c4587t_closed : every (GhostNGram.checkLocal c4587M c4587S 1) c4587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4587tl c4587tr (by decide +kernel) c4587tl_closed c4587tr_closed
noncomputable def c4587 : VerifiedNonhalting4 := ⟨c4587M,
  GhostNGram.check_neverHalts c4587M c4587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4587t_closed)⟩
noncomputable def c4588M : Machine 4 := unpackMachine4 16680655557
noncomputable def c4588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c7cf1f037c3100c3030c0f00f1
noncomputable def c4588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcffefffbcfe0fcbc3e33f83fe
noncomputable def c4588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4588tl c4588tr
noncomputable def c4588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4588t⟩
theorem c4588tl_closed : every (GhostNGram.checkLocal c4588M c4588S 1) c4588tl.values = true := by
  decide +kernel
theorem c4588tr_closed : every (GhostNGram.checkLocal c4588M c4588S 1) c4588tr.values = true := by
  decide +kernel
theorem c4588t_closed : every (GhostNGram.checkLocal c4588M c4588S 1) c4588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4588tl c4588tr (by decide +kernel) c4588tl_closed c4588tr_closed
noncomputable def c4588 : VerifiedNonhalting4 := ⟨c4588M,
  GhostNGram.check_neverHalts c4588M c4588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4588t_closed)⟩
noncomputable def c4589M : Machine 4 := unpackMachine4 16744663217
noncomputable def c4589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c703100c303000c7c31
noncomputable def c4589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cbccdc037c0d3337c32
noncomputable def c4589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4589tll c4589tlr
noncomputable def c4589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc033ffbffe30fc3fe33fbcfeffc83f2cfc8ff2f0fb3fe
noncomputable def c4589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4589tl c4589tr
noncomputable def c4589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4589t⟩
theorem c4589tll_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589tll.values = true := by
  decide +kernel
theorem c4589tlr_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589tlr.values = true := by
  decide +kernel
theorem c4589tl_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4589tll c4589tlr (by decide +kernel) c4589tll_closed c4589tlr_closed
theorem c4589tr_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589tr.values = true := by
  decide +kernel
theorem c4589t_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4589tl c4589tr (by decide +kernel) c4589tl_closed c4589tr_closed
noncomputable def c4589 : VerifiedNonhalting4 := ⟨c4589M,
  GhostNGram.check_neverHalts c4589M c4589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4589t_closed)⟩
noncomputable def c4590M : Machine 4 := unpackMachine4 17384663217
noncomputable def c4590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f337c0d3337c32c3c7c3103c403100c3c30c0c700d
noncomputable def c4590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff3fbc33f0ffff2f0fb3f2f3c83f23fc8cfe
noncomputable def c4590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4590tl c4590tr
noncomputable def c4590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4590t⟩
theorem c4590tl_closed : every (GhostNGram.checkLocal c4590M c4590S 1) c4590tl.values = true := by
  decide +kernel
theorem c4590tr_closed : every (GhostNGram.checkLocal c4590M c4590S 1) c4590tr.values = true := by
  decide +kernel
theorem c4590t_closed : every (GhostNGram.checkLocal c4590M c4590S 1) c4590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4590tl c4590tr (by decide +kernel) c4590tl_closed c4590tr_closed
noncomputable def c4590 : VerifiedNonhalting4 := ⟨c4590M,
  GhostNGram.check_neverHalts c4590M c4590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4590t_closed)⟩
noncomputable def c4591M : Machine 4 := unpackMachine4 16744671217
noncomputable def c4591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c0c83f23334c0df037ccd33c40f1c3c4c3100c3030f0c7cf1
noncomputable def c4591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffffb3fe3ff8c03f3fb0fe33fbc3effcb03e03f83fe
noncomputable def c4591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4591tl c4591tr
noncomputable def c4591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4591t⟩
theorem c4591tl_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591tl.values = true := by
  decide +kernel
theorem c4591tr_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591tr.values = true := by
  decide +kernel
theorem c4591t_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4591tl c4591tr (by decide +kernel) c4591tl_closed c4591tr_closed
noncomputable def c4591 : VerifiedNonhalting4 := ⟨c4591M,
  GhostNGram.check_neverHalts c4591M c4591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4591t_closed)⟩
noncomputable def c4592M : Machine 4 := unpackMachine4 17384671217
noncomputable def c4592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f2f034ccdf3340f1c3c4c3100c3c30f0c4c0d
noncomputable def c4592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef3f8c33f0f80fe3fcbff2c0fb0fe
noncomputable def c4592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4592tl c4592tr
noncomputable def c4592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4592t⟩
theorem c4592tl_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592tl.values = true := by
  decide +kernel
theorem c4592tr_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592tr.values = true := by
  decide +kernel
theorem c4592t_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4592tl c4592tr (by decide +kernel) c4592tl_closed c4592tr_closed
noncomputable def c4592 : VerifiedNonhalting4 := ⟨c4592M,
  GhostNGram.check_neverHalts c4592M c4592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4592t_closed)⟩
noncomputable def c4593M : Machine 4 := unpackMachine4 16744679217
noncomputable def c4593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc00ccff33fbff2f0fbcfecfcbc0d0fc80f100c3c31c3c4ff2
noncomputable def c4593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4593t⟩
theorem c4593t_closed : every (GhostNGram.checkLocal c4593M c4593S 1) c4593t.values = true := by
  decide +kernel
noncomputable def c4593 : VerifiedNonhalting4 := ⟨c4593M,
  GhostNGram.check_neverHalts c4593M c4593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4593t_closed)⟩
noncomputable def c4594M : Machine 4 := unpackMachine4 17384679217
noncomputable def c4594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c3203370cd33340f1c3c7c3000c0c30f0c7c0d
noncomputable def c4594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cc03fc0fccfef3fbff2cfc8ff2f0fb033
noncomputable def c4594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4594tl c4594tr
noncomputable def c4594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4594t⟩
theorem c4594tl_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594tl.values = true := by
  decide +kernel
theorem c4594tr_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594tr.values = true := by
  decide +kernel
theorem c4594t_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4594tl c4594tr (by decide +kernel) c4594tl_closed c4594tr_closed
noncomputable def c4594 : VerifiedNonhalting4 := ⟨c4594M,
  GhostNGram.check_neverHalts c4594M c4594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4594t_closed)⟩
noncomputable def c4595M : Machine 4 := unpackMachine4 17704679217
noncomputable def c4595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff343f20f373cd3f340f1c3c7cf000c0cf0f0c7c0d
noncomputable def c4595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03303ff0fff0f8cfe3fcbff230fbcfe
noncomputable def c4595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4595tl c4595tr
noncomputable def c4595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4595t⟩
theorem c4595tl_closed : every (GhostNGram.checkLocal c4595M c4595S 1) c4595tl.values = true := by
  decide +kernel
theorem c4595tr_closed : every (GhostNGram.checkLocal c4595M c4595S 1) c4595tr.values = true := by
  decide +kernel
theorem c4595t_closed : every (GhostNGram.checkLocal c4595M c4595S 1) c4595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4595tl c4595tr (by decide +kernel) c4595tl_closed c4595tr_closed
noncomputable def c4595 : VerifiedNonhalting4 := ⟨c4595M,
  GhostNGram.check_neverHalts c4595M c4595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4595t_closed)⟩
noncomputable def c4596M : Machine 4 := unpackMachine4 16680695237
noncomputable def c4596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7c313c33f0c03c7c0ccfc0c0cc3c0030c0c00f00fc030c
noncomputable def c4596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cff0ff8cfef3f8ffe0fc8fcdff34ccdffc7c0df337c3e
noncomputable def c4596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4596tl c4596tr
noncomputable def c4596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4596t⟩
theorem c4596tl_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596tl.values = true := by
  decide +kernel
theorem c4596tr_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596tr.values = true := by
  decide +kernel
theorem c4596t_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4596tl c4596tr (by decide +kernel) c4596tl_closed c4596tr_closed
noncomputable def c4596 : VerifiedNonhalting4 := ⟨c4596M,
  GhostNGram.check_neverHalts c4596M c4596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4596t_closed)⟩
noncomputable def c4597M : Machine 4 := unpackMachine4 16680695337
noncomputable def c4597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8cff0fcbc3e33fbc3103c4c0c00c000cf033c0d
noncomputable def c4597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4597t⟩
theorem c4597t_closed : every (GhostNGram.checkLocal c4597M c4597S 1) c4597t.values = true := by
  decide +kernel
noncomputable def c4597 : VerifiedNonhalting4 := ⟨c4597M,
  GhostNGram.check_neverHalts c4597M c4597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4597t_closed)⟩
noncomputable def c4598M : Machine 4 := unpackMachine4 16680695437
noncomputable def c4598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c4598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7f3cf0f033c3cf3c31
noncomputable def c4598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c4598tll c4598tlr
noncomputable def c4598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33ffcfefcf8cfe3ff83f23f37fcdf337c0dfc34ccd0f37c3e
noncomputable def c4598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4598tl c4598tr
noncomputable def c4598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4598t⟩
theorem c4598tll_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598tll.values = true := by
  decide +kernel
theorem c4598tlr_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598tlr.values = true := by
  decide +kernel
theorem c4598tl_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c4598tll c4598tlr (by decide +kernel) c4598tll_closed c4598tlr_closed
theorem c4598tr_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598tr.values = true := by
  decide +kernel
theorem c4598t_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4598tl c4598tr (by decide +kernel) c4598tl_closed c4598tr_closed
noncomputable def c4598 : VerifiedNonhalting4 := ⟨c4598M,
  GhostNGram.check_neverHalts c4598M c4598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4598t_closed)⟩
noncomputable def c4599M : Machine 4 := unpackMachine4 16680695457
noncomputable def c4599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fc3f2f0f8cfef0c40f100c0c3cf0f3c0d
noncomputable def c4599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4599t⟩
theorem c4599t_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599t.values = true := by
  decide +kernel
noncomputable def c4599 : VerifiedNonhalting4 := ⟨c4599M,
  GhostNGram.check_neverHalts c4599M c4599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4599t_closed)⟩
noncomputable def c4600M : Machine 4 := unpackMachine4 16680695537
noncomputable def c4600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f313ff3cfc0ff3ffc03f0f3cfcf0c3c00c03f0f0f0cfc
noncomputable def c4600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff3fbf3e33f8ffe0fcbccdff37c0d0fc7ff1fc37c3e
noncomputable def c4600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4600tl c4600tr
noncomputable def c4600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4600t⟩
theorem c4600tl_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tl.values = true := by
  decide +kernel
theorem c4600tr_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tr.values = true := by
  decide +kernel
theorem c4600t_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4600tl c4600tr (by decide +kernel) c4600tl_closed c4600tr_closed
noncomputable def c4600 : VerifiedNonhalting4 := ⟨c4600M,
  GhostNGram.check_neverHalts c4600M c4600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4600t_closed)⟩
noncomputable def c4601M : Machine 4 := unpackMachine4 16680695557
noncomputable def c4601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c0df0c7f3103c433c3cf0c3c00c0330f0f3f3c
noncomputable def c4601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe33fccfef3f8ffe0fcbc3e0334ccdf337f3e
noncomputable def c4601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4601tl c4601tr
noncomputable def c4601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4601t⟩
theorem c4601tl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tl.values = true := by
  decide +kernel
theorem c4601tr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tr.values = true := by
  decide +kernel
theorem c4601t_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4601tl c4601tr (by decide +kernel) c4601tl_closed c4601tr_closed
noncomputable def c4601 : VerifiedNonhalting4 := ⟨c4601M,
  GhostNGram.check_neverHalts c4601M c4601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4601t_closed)⟩
noncomputable def c4602M : Machine 4 := unpackMachine4 16680695597
noncomputable def c4602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80ff0fc80f1f037c3c00c0c3cf0c4c3e
noncomputable def c4602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4602t⟩
theorem c4602t_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602t.values = true := by
  decide +kernel
noncomputable def c4602 : VerifiedNonhalting4 := ⟨c4602M,
  GhostNGram.check_neverHalts c4602M c4602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4602t_closed)⟩
noncomputable def c4603M : Machine 4 := unpackMachine4 16744703217
noncomputable def c4603tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed8bd4fec901daa7ab174003bd58f350000ac7a8740038158f353b62053fb24000000328100018f50a05b1929ea7e000000000601b19000a7e03b520000a04edd8000515
noncomputable def c4603tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b6205625eced8bd5897b01daac7a3480038003697000f8f51a5c076800048e01da001769800000653823b6e053d5d4edbbd4f5750001ea14e08076a9fdbc6
noncomputable def c4603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809645677) c4603tl c4603tr
noncomputable def c4603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x158f3d5802b18f51ea7814f53d400280018000), (unpackWindows 4 3 5 0x3b6203b40038000), c4603t⟩
theorem c4603tl_closed : every (GhostNGram.checkLocal c4603M c4603S 2) c4603tl.values = true := by
  decide +kernel
theorem c4603tr_closed : every (GhostNGram.checkLocal c4603M c4603S 2) c4603tr.values = true := by
  decide +kernel
theorem c4603t_closed : every (GhostNGram.checkLocal c4603M c4603S 2) c4603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809645677) c4603tl c4603tr (by decide +kernel) c4603tl_closed c4603tr_closed
noncomputable def c4603 : VerifiedNonhalting4 := ⟨c4603M,
  GhostNGram.check_neverHalts c4603M c4603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4603t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
