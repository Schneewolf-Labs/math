import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c569M : Machine 4 := unpackMachine4 781508677
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008c0d3337ccd30c40f100c3c3030f30f1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf0ec03830ecc3bf0e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 787908677
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5992000e054002b35772d59920000a0400000032810000e90ca04002ddd258c0156386ae600005dd218000000000600c928000180000a0001630055e99abe0
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabc3357abb2af10d5eaecabc334cd562af10d33558ab300004830001abba458ab30070d265e2ba66997578a8e1a65d01560000c08055eaeec4a
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741701421) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x386b4cd435766af77480386aee8698cd300018000), (unpackWindows 6 3 5 0xabc00ab599255980028000), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741701421) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 791108677
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f99c33c16648000281002e38333c000bce0ccf02aee01c33c0d5dce199c0002ec6333c0002800058c00000000600c9280001803576386670000bc18ccf0
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558e1985d0001386617406ac330db90000c666174000419985d00010672e640558e1cb995992000e054000660e8150000c672e640004e1cb99
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x43303022acc01c3898055800030200010740c08000333030201aa01c199406ae67066501ab063199406a8e0c66501ab383199406ac33386d
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30e19ac3000d3866b0c003660eac3000cc666b0c0034199ac3000d38339580036670e56000cc633958003418ce56000c3833958ab30000483
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741541678) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28640331365) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1386470cc19963330cce198667000e1983a7060e0c8318c6300018000), (unpackWindows 7 3 5 0x354055acc92acc00180028000), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741541678) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28640331365) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 794308677
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33430f1cc3c430cd3c0f33031000c0f0300c0f000f1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c333f0c3bc03300ccffc02fc0080c023f008030e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 803908677
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cdc3c4c0d0334ccd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbf0200fb302ff37c020c08f02
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033ccf8f3efcf80f3
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 807108677
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c3c00c3c3030f0c31
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf3efcf833e3337ccdf00b33e
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 813508677
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030f00f1
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3ccf8f3e30fbc3e0cfbf3e
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 819908677
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f10f3f33cfccc0c4303c0c3f00cf0000c0f0303f3c330fc
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcfbc0333ccf80f3ef3cf8f03e00cfb33cdcc33433cd3c00bc33e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 5 3 2 0xfcc3f00), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 3328716677
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3fc02c0cf30f33340f1c3c4c3c00c3c3030c7ccd
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 4608716677
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf334c3100c3c3030f00f1
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3f033030b0c200cc00f
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 5888716677
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008c0d3337ccd30c40f100c3c3030f30f1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00fc0cc0f3c3cf00f
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 8448716677
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5992000e054002b31772d59920000a0400000032810000e90ca04002ddd258c01563862e600005dd218000000000600c928000180000a0001630055e198be8
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabd330cc572af50c3315cab30070c272af4cc5eaecabd4317abb01578bbb528ab300004835eab86619757aa8e1865d01560000c0800062ee917
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741439277) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x38630cc4317662f774803862ee8618cc300018000), (unpackWindows 6 3 5 0xabd00ab599255980028000), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741439277) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 9728716677
noncomputable def c581tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aee01c37826bb8070de09aef0dc36c00998370db802670dc36e26bb8070db09aef07436c0002800058c00000000600c9280001809aee00036c26bb8370db0
noncomputable def c581tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2670dc17b29d9c3705eca76707417b009983705eca7660dc17b009980705eca76601c17b0002c370de09aef07437800028370de0a76600017b0099c1d05ec
noncomputable def c581tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740101600) c581tlll c581tllr
noncomputable def c581tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13b83a70574e801b9c101563862e653358e18b99ecd63862e640006e0e8150000e86e0540006e182810000000ca040003a182815992000e0540006e1b815
noncomputable def c581tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd63832f47b358e0cbd10013b86e135335800cbd1ecd60032f4574eee1b9c10013b83a13574eba1b9c15d3a386e704004ba1b9c10013b86e70574eee0e84d
noncomputable def c581tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222752705) c581tlrl c581tlrr
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1538806252161) c581tll c581tlr
noncomputable def c581trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd6e86e177b35ba1b85d0156386e1753358e1b85decd6386e177b35ba18bd14cd6006e177b35ee0cbd1ecd6e832f45335ee0cbd14cd6e862f47b35801b85d
noncomputable def c581trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecd6386e909335ba1ba424cd6006e90bb35801ba424cd6386e90bb358003a424cd7b83a90bb358000302ecd7b86e17405580003024cd6000e90bb35ee0ea42
noncomputable def c581trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320146810973) c581trll c581trlr
noncomputable def c581trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10dc309c099837072f2acc01c309e6b30070c270001074309c00041d048300010dc120cab300004834cd7b86e90bb35ee1ba429acc000120e6ba000060f
noncomputable def c581trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26ba437066f9ae907431de6ba007066f9ae907419be6ba037066f9ae80dc3aee6ba4370ebb000b0dc1cbc099c37072fa7670dc1cbe6ba000066f
noncomputable def c581trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2875886864175) c581trrl c581trrr
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4068871354946) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320092224465) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b86dd0d8e1b00370dc01b841d000e1b8380018000), (unpackWindows 13 3 5 0x2e9d9ae94ecc099f66b4cd602ad66480099acc55980028000), c581t⟩
theorem c581tlll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlll.values = true := by
  decide +kernel
theorem c581tllr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tllr.values = true := by
  decide +kernel
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740101600) c581tlll c581tllr (by decide +kernel) c581tlll_closed c581tllr_closed
theorem c581tlrl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlrl.values = true := by
  decide +kernel
theorem c581tlrr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlrr.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222752705) c581tlrl c581tlrr (by decide +kernel) c581tlrl_closed c581tlrr_closed
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1538806252161) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trll.values = true := by
  decide +kernel
theorem c581trlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trlr.values = true := by
  decide +kernel
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320146810973) c581trll c581trlr (by decide +kernel) c581trll_closed c581trlr_closed
theorem c581trrl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trrl.values = true := by
  decide +kernel
theorem c581trrr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trrr.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2875886864175) c581trrl c581trrr (by decide +kernel) c581trrl_closed c581trrr_closed
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4068871354946) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320092224465) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 11008716677
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33430f1cc3c430cd3c0f33031000c0f0300c0f000f1
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f00ccfc33300c3ffc02fc0080c023f00bc033
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 12288716677
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9de6739b8027601ce6e009d8e739b8027739ce6e009dcdd6cb000000000600c928000180000a000163175d80039b8
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e66edd92aea01bb7640048e6edd9001339bb76566480037150276eb666e166480002810000000ca04004baccdc1
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42374216120) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59904830012eb65db405580003022acc000120c004e67376d2aea01cddb40048e7376d001339cddb4004db3376d
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558e6eb57000199bac9c0005b2eb27000b37598bcab3006eb270001975920c0003acc8170156375aa6c0004e6eb27
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81618051) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303571929) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xeb666eb5b33cce739cc7398073b65d99ba7370e6e00dceb300018000), (unpackWindows 7 3 5 0x55d4055acc9001255980028000), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42374216120) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81618051) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303571929) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 16128716677
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c3c00c3c3030f0c31
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff0333337ccdf00833f
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 17408716677
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4ccdf334c3100c3c3030f00f1
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f330bcc2c0cc33f
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 18688716677
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030f00f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3fc0cfc3333cfc3f
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 22528716677
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c73031003c4f0f1fc0f0333c000c0f0300c0f3f33c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0cfff0c2f00cfc03f3c00bf002ff3c430cdcc334f0c2
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 23808716677
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0cfcfcc23c0080cc2f00cc00f10c334303c000c0f030cc0c730cd
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 25088716677
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x136b5ad5405580003022ae601bad54004d5b6b550012db5ad5400000032815992000dc54002800058c00000000600c92800018059920000a04004daadb45
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bad56af0156375ab3c00055b6aa70000db5aa9c0005ad6aa700016ab625c0558dd599b000156c520c00036d548300016b5520cab3006eaa7
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735244715139) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad66dac375aadb3ad500dd6ab40018000), (unpackWindows 5 3 5 0xab599255980028000), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735244715139) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 25088756677
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf008cfdf3f4ffd30c40f100c3c3030f30f1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 771972677
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cff0ffcfff0c3c00c3c30c0f03fc
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef338c02c3c4cfdf3f7c02
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 775172677
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f33f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4ffcf3f03fccff3ffc
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff3bc0e3ff7ffdf008cce
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 778372677
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffc30c43fc00c3c3030f33fc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033333bcce00cfc0233f7cfd000b00e
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 791172677
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb59356300028e4d58c000b2935630000564d18000000000600c92800018000012934600002800058c
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3949ab400049a32815992000e25566480002810000dab5e500558e4da982acc01c6e900000003281
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77911956) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156394a4d80558000302015601ca4d800036b26bd000b5949ab4002c9b56ad00012949af4ab300726dd
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2acc000120c007c9b593659ae000e518007d6529360157294a4d8007ca529360157594a4d8055b6b2936
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028284214) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749020845) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126d5b59565294a43948039564d949a39340018000), (unpackWindows 5 3 5 0xab599255980028000), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77911956) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028284214) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749020845) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 794372677
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd003c430f1cc3c403fcf0ff0303c000c0f0303c0f33031
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0ccc30cecc33bc033ff008030efc0080c023f00bc30e
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 803972677
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33fc3ff3c3c00c3c3030f03fc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbcfd03c70f133f7c02
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 807172677
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73fc3ff3ffc33f3cfc00c3c3030f03fc
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfe33f7cfd03c70f1f0f7c02
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 810372677
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4ffcfff03fc00c3c3030f33fc
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc02c3c4cfdf3f7c3e
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 819972677
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3fbcfdc3c4cfdf008c313ff3ffc0ff0030f0c0c3ccff00f1
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 823172677
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c4c3103c4ffc0ff33fcfff0cfcffc0c3ccfc0030f0c03f03fc3cfc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfef00bc3ef3f8ffd0ff73fd33f73f13fc7ff1f3f7ffd
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 771980677
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f30fc33f303c00c3030f0c0c3c
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f13ff3ffc30c70f1
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3fc7ff133f43fd
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38ccef008c0ef03bcce
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 775180677
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c40f1c0c4c31c3c4ffc33f3cfc30f003030c3c30f0f3ffc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcceff3bc023ff7ffdf0383fd33f7cfd03f4ff1ffc703dc3f73fd
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 778380677
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4ffcfff0cfc00c3c3030f3cfc
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4ff1c3c43f1cfc7ff1
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c603tll c603tlr
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffce00cc3cec33bccecf3bc0e003b00ec008ffdfff4002f0080ce
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 791180677
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aea01be370002be4d8bc000b29362f0002b5ed8bc00000000600c928000180000a00016300028e4d8bc
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15637dea640003e4d79500012935e5566480037950000000ca040003daf281000126bca0400035ed795
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1538806252161) c604tll c604tlr
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2acc000120c058ca529365d62000e4f80588e52936016201ca4d8058b5f29360162f94a4d80558000302000b2949b140558e4d7d5000a3949b14002c9af6ad2aea01c9b14002b5f26c5000af949b14058c9af936
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735245171621) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4a527ca43949af90072935e01be526be4d1c9ad7b40018000), (unpackWindows 6 3 5 0xaba80ab599255980028000), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1538806252161) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735245171621) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 794380677
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabb806f9fc002e3cbe7f0dddb339cd037774667340ddd8f39cd037779ce7340ddde68ccc03776000f340002800058c00000000600c92800018037763a33300ddd8079cd0
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6ee734db101ba01e5fb406e8f34db101bb46436c406e8074db101baccd36c40558dffb99000197fee640000003281002f9cbe7f166480002815992000de54ab3006ffa5
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3140680188) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17798003a3e05e601e68f8000320c81600010640c080005190302000b46418b8003332fff5000d9cbffd406ee7397ed01ba3ce5fb406eb3397ed000c3cbffd40558000302
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30e8cec3000d9a33b0cab3000048301563a32178000668c85e000cc833b0c00b8f3464e002eccd1938179e739a3e05e63ce68f8179b339a3e2aee01d193800be73464e
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101419948606) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29747681261) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x19ce599c8f39a33201e739a33341e6801d28c8672f665e3cbc037e68c1d18c8300018000), (unpackWindows 9 3 5 0xdd2aee005c055acc92acc00180028000), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3140680188) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101419948606) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29747681261) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 803980677
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f1fff0c31c3c4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f00bc3ef3fb3fd3ff7cfdffc4cfd0ff7ffd
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 807180677
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f130c7c31c3c7cfc3ff0c3c00c3c3033f3ffc
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfc3efff7c02f3f83fdcff4cfdffc7c3df3f4ffd
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 810380677
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f130c40f1c3c7cfc3ff0c3c00c3c3033f3ffc
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f00bc3ef3fb3fd3ff7cfdffc4cfd0ff7ffd
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 819980677
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f130c40f1c3c7cfc3ff0c3c00c3c3033f3ffc
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f00bc3ef3fb3fd3ff7cfdffc4cfd0ff7ffd
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 823180677
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f130c40f1c3c7cfc3ff0c3c00c3c3033f3ffc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f00bc3ef3fb3fd3ff7cfdffc4cfd0ff7ffd
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 771988677
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fc30c40f130f3c3c00c3030f0c00fc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ce3f3bfcef008c0ef3c4cfdf3f43ce
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 778388677
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f4c3100c3c3030f00f1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f3bfce00cc3ce00380cec33b3ce
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 794388677
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3f00cc03f300f380f023fc0bc3cecc3f400f10c3f4303c000c0f030cc0c4f002
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 803988677
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c4cfc00c3c3030f3cfc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fef3f7c02f0fb3fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 807188677
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb033cffbc020ff8ffe33f40f1c3c4c3c00c3c3030c7cfd
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 810388677
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c3c3030f00f1
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fef0f8cfef3fb3fe
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 819988677
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10fff33ffccc0c4303c0cff00ff0000c0f0303ffc333fc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffbc0333cff80ffef3ff8f0fe00ffb3ffdcc3f43ffd3c00bc3fe
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 823188677
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aea01bef90002c66dbc4000b39b6f10002b62dbc400000000600c928000180000a00016300028e6dbc4
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad8cdb74002cdb16ad2aea01cdb7566480037950000000ca0400045b1281000136c4a040558df9a99
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1538806252161) c618tll c618tlr
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2acc000120d75b80039be015639b635805bc6739b6016ed8ce6d805b8e739b6016f39ce6d805bcdb19b6000139b6258ab3006fca60000d8b6258002c6736dd000b39cdb740558000302000119b625805b80739b6
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686241501) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e738ce639cdb1980739b6201be736c66d1cdad8b40018000), (unpackWindows 6 3 5 0xaba80ab599255980028000), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1538806252161) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686241501) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 5888796677
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c4cfdf3f4c3100c3c3030f00f1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfc0cc00f033c3cf
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 8448796677
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000d80ca04055cab2ae001576acab816648000281000a0001630002d5b058c00000000600c928000180000156c06000558df6a98
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabc56559372af0fb564dc0004aad81700016ab605cab3006fb2701572ab7108055daadc42000b5955ab4002bed56ad01560000c08ab30000483
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1538806265749) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x37d9f6ad655b5652acaad8006fb55b2ab40018000), (unpackWindows 5 3 5 0xab599255980028000), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1538806265749) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 11008796677
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cff0fcc03cff00cc0f023fc0803f3cc3f400f10c3f4303c000c0f030cc0c4f002
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 18688796677
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0cfc33f0ffcff
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 23808796677
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff0ffcffc23c0080fc2f00cc00f10c3f4303c000c0f030cc0c730fd
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1027852677
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f00fcc3f3cf000c303033c0c3c
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ff37c02303b3cd33c7cf10f34fcd
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1031052677
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c40fcc3f3031f3c003c00c0c3033c0c3c
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f008c0ecf34fcd03370cd0f37fcd
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1034252677
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7cfcc3f0cfc03c7cf030f30f000c00f033c00fc
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033f008c0ef038fcdff343cd3fc7ff1cf37002
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1037452677
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c0e3f343cdcf37fcd03c40fcc3f3cf000c0cf030f30f1
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1043852677
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f00fcc3f003c00c0cf0f3c303c
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02303bfcd0f373cd3f34c02
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1047052677
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c70fc03c4c3c00c0cf0f3c00fc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038fcdc0343cdcf37fcd
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1050252677
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4cfcf3f30f103f3cf030f30f000c00f033c30fc
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033303800ec03bc0e3008002c008fcd0f373cdff37c02
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1059852677
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c40fcc3f00f1f3c303c00c3c3033c0c3c
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc0230f8fcdf3343cdcf37fcd
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1063052677
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c40fcc3f3c31f3c303c00c3c3033c0c3c
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f008c3ecf34fcd3337ccd0f37fcd
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1066252677
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3f343cdcf37fcd03c40fcc3f3cf000c0cf030f30f1
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1069452677
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0cfcf3f0c3c00c0cf0f3c00fc
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3ec0cffcd0f373cd3f37c02
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1075852677
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3f343cdcf37fcd03c40fcc3f3cf000c0cf030f30f1
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1079052677
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f103f30fc03c403c00c0cf0f3c0c3c
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc0230f8fcdc3343cdcf37fcd
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1024660677
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c7cf000c0c3033c0c3c
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffcdf00b3cd03370cd0f34fcd
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1027868677
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0cec338c023f37fcdf0083cd03c70f100f003033c3cf030f33cd
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1031068677
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f100c7031c3c4cfcf3c0c3cc3c003030c00f033c3cfc
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c338033f03bc0200380ceff373cd3f370cd00340cd0f34002
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1034268677
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1f3f00f10fc7cf030f30f000c00f033c0cfc
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc0ce003bc0ec338002c008fcd0f373cdff37c02
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1043868677
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0083fcd3c0080ccd0f0f000f10cf34fff03f3c0f3f00fcc00030030c033303c3c0303c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3f33cfc3f3f3ccfcc33f0ccfc0f333f38ccce30f380f0e3fc08030e3033bc033
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1047068677
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033033b0ceff343cd3f37c02fcc43313cc7cf000c0cf030f00f1
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1050268677
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c433fc0fff030fc0c0f03c3c0f3f03ff03cfc00ff03f3c00030003c0f0f00cfc0fff0
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00e00038300e0fc08f30203c08ff023f00800023c0080fcd03fc433cd0ff343302
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff380fce33f38c3ce3f33803ce3cf38f0ce3fc38c0ce3cc383c0e3f038330e0fc38ccce
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff303fcccff330fcfccf300fcfc3f3f03cfcf33303cfcc33f00cc0c33f0cccccf3
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1059868677
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb033f008fcdff340fe0f340f1c3c7cf000c0cf030f33cd
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
