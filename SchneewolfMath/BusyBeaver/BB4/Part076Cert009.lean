import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c658M : Machine 4 := unpackMachine4 1473903287
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c333f00c0c33330cc0c033300c0000300000c000f00c
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f4c0f1f03c4003df00c400f1000c70031300c700f1
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8f0f2fc3c803f2f03c830f2003cb00f2303cb30f2
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3000fc0033003cf3f2f0fc833f2ccfcbf3f2
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 2753903287
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00f7c0f1000f700f1c00c400f1303c7f0cccc330f0cccc03000000c000300c0c3300031
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3000cc00f3cfc833f2ccfcbf3f230fc803f2c0fc8c0f2003cb00f2f03cbc3f2
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 4033903287
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00f7c0f1000f700f1c00c400f1303c7f0cccc330f0cccc03000000c000300c0c3300031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3000cc00f3cfc833f2ccfcbf3f230fc803f2c0fc8c0f2003cb00f2f03cbc3f2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 5313903287
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33330cc3c333300c0000030000c03030cc
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8003dc00f4c0f1c00c400f1c03c7c0f1
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c661tll c661tlr
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cc0033003ff3f2ccfc8f3f2c000fc3f2c0fc8c3f2f03c800f2c03c8c0f200fc833f2
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 7873903287
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b90000a6740002a0a99d0001054ca04076805375400000008a040002a73281000f05414e0003aa7371401da01414e0003800271400000000401c838000100000f054dc50003aa70538
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dd382a13c077415384f01dc282a13c077000040b3b5c000a13c0772a0a84f00013994e0800000453820000a994e080038a0a9b50001054e6740770053aa13b900000e080038a756ba
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81832349) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9ce0a9805354e105400284e0a541428280010000), (unpackWindows 5 3 5 0xee01da77200038000), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81832349) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 10433903287
noncomputable def c663tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d748c68e0eb58002a3801d718c68e0003c631614000000004018838000100000e0009850003d231614
noncomputable def c663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a46274ec4000289d000148c6274000463128101d71a468e0075805164c00000008a040005231281
noncomputable def c663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31552248376) c663tll c663tlr
noncomputable def c663trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d601396c8000004538200011894e08003d2348ad000e2a462b407580548ad000f18d22b4ec40000382
noncomputable def c663trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d91a45d1c076523174701d82a45d1ceb60002747000f48b96c80038a335b201d8000102c0764631747
noncomputable def c663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013114290) c663trl c663trr
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675718049) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x291a463400a91a44548d2318c6201440010000), (unpackWindows 5 3 5 0xec01d676200038000), c663t⟩
theorem c663tll_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tll.values = true := by
  decide +kernel
theorem c663tlr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tlr.values = true := by
  decide +kernel
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31552248376) c663tll c663tlr (by decide +kernel) c663tll_closed c663tlr_closed
theorem c663trl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663trl.values = true := by
  decide +kernel
theorem c663trr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663trr.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013114290) c663trl c663trr (by decide +kernel) c663trl_closed c663trr_closed
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675718049) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 20673903287
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b90000a6740002a2a99d0001154ca04076805375400000008a040002a73281000f15454e0003aa7371401da01454e0003800271400000000401c838000100000f154dc50003aa71538
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dd38aa33c07745538cf01dc28aa33c077000040b3b5c000a33c0772a2a8cf00013994e0800000453820000a994e080038a2a9b50001154e6740770053aa13b900000e080038a756ba
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81963421) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9ce2a9805354e31544028ce2a545428a80010000), (unpackWindows 5 3 5 0xee01da77200038000), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81963421) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 23233903287
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccfc03030cccc333300c0000030000c030f00c
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30032f03c4003dc00f700f1000c70031003c4c0f1
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f23c3cbf0f200fc830f2c03c8c0f2f03cb30f2
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3000fc003300fcf3f2f0fc833f2ccfcbf3f2
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 193911287
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cb003c3c803203c8cf200f4031c0c4c0c0000c00f03303d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 197119287
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f00e33cbcf2003b003
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 200319287
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f00e33cbcf2003b003
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 203519287
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f00e33cbcf2003b003
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 206719287
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3c03800333cbcf2003b003
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 213119287
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dc01431a15770050c6872ae8861cd157761b4c2872ae2861cd1cabb69873472ae00010800038002714000eda09c5000061b410000000000401ca3800010072ae000102007761b4c28
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee500089ddbb940022774003b6986b9000e8861ae5caba2186b972aeda61ae6ee5000299d000e2861ae4000368228155dc04431a000000022813b94000a675cab8a186b9
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944936552) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ee5430dbd23b954c36f4aeed000884ebbb4000a138eed000884e3b950c36f4aee50002bc2bb940022f08000430da1e00000114e08000504538200014c36878eed000284e
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1577011056355dd86d158d5770113d2b55dc014f4ac0770113d2b55dc014158c077000050b01dd86d142cee5530da5e3b950c3697aee5430da5ebb954c369780770053d2b
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222654737362) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6d30886050c61b402200142986c30d0010da080010000), (unpackWindows 7 3 5 0xe55d57700eebb9477280038000), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944936552) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222654737362) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 216319287
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c800f2000f4c031f00c7003d000c4f00cfc030300c000003000cc0330031
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c30030cc003f000f00c300038f0f2fc3c830f2303cbc0f2cc3cb000e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 222719287
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0f4032c0c8031c0c4c0c0000c00f03003d
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc03030f0c3000f003f3c800ec038c03
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 229119287
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fb003
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 238719287
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c803dc0f4032f0300310000c003033031
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3c0fb00333cbcf200f8c03
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 245119287
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec4000289d000e27d96c4076004fb6000000008a040002e62281000e0009850003ae62614000000004018838000100000165cc4000765975b20
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76597340b01d8014708cec43ecbace3b115b2eb38076000040b0000fb2e67800056cb99e3b100000e08000004538200013114e08ecc00027c6
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988505521) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x175b09f6b2eb65cc027d6cb7d96b9880010000), (unpackWindows 4 3 5 0x1d876200038000), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988505521) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 251519287
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fb003
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 254719287
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300310000c003033031
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fb003
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 385775287
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300340f230300003000031
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 385783287
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300340f230300003000031
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 385791287
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c03203c80310000c00303000d
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 385799287
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0f2000c0310000c00303000d
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 385815287
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300340f230300003000031
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 385823287
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300340f230300003000031
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 385831287
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c03203c80310000c00303000d
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 385839287
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0f2000c0310000c00303000d
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 385855287
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300f40f230300003000031
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 405063287
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30303c8f3100f40ce00c4c0c3c303000000c003c00c31
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 408263287
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30303c8f3100f40ce30c4f0c00c4f000000c003030331
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 414663287
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c30c0f303033803d03cb00330c4f0c00c4f000000c003030f31
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 437063287
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f0c00c43c00000c003c00c0c
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30c0fe3cc403d03cb003
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 446663287
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f0c00c4f000000c000c00c0c
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0f00300f40f203fb303
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 385871287
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb003f0f4c32f0c803100f7c000000c003030c3d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 385879287
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0f2000f00330300310000c00003003d
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 385895287
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30c0f20cc403dc00cc0c3c30f000000c000300031
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1665903287
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77a94a6403c280529920f0a294a430000e0029900077814a640000ecbde050f0a000a430000000004000038002814000ea65e050f0a014a430
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x532e7400000022810000a65ca0400032f728101dea522190077814c8643c280532570f0a294c95c01de0522190077a94c864
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033519801928) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78000050b3be0002948c0005ee5382000ea465f08003a9997c201e0a5333440000045382000ea532ef40780148cd101e0a52334400032e5382
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0a65e97e149294a53301e0053297c078294ca5f3be005294ce149014a5333be0a52948cef8000a533852400294ccef8294a533
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028646020387) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43613085) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcbdd4cba94c0298a5280a5000a529005200010000), (unpackWindows 5 3 5 0x1e1401e003bc0038000), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033519801928) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028646020387) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43613085) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 4225903287
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7782d58643bde0b5619007780558643bde0156191ef78055864000ea6560521248000b28000000004021248000100000e000a050003800a640
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7be00157325f090016aa501e00157324ef80055cc93c24000aa95f090002aa500000008a04000299528100000532a74f090016aa5
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128025049188) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bde2ae5f080038ab97c201de2ae5f08ef78ab97c20000ca94e09f09000048a3be00b57325ef802d5cc900000114e08f09000a4b2
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7be0005a55def8000295701e0053255cef800169577c240001368078000050b01df6ae5f08ef7dab97c27bdf6ae5f08ef80002957
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034655682) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32215227593) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2c0b554ca8055029800280010000), (unpackWindows 10 3 5 0x1f091e127be077c00783def3bde03bc0038000), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128025049188) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034655682) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32215227593) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 8065903287
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03c03d03c83f233300310000c0030300f1
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 10625903287
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d03c43f13f30f0c3330031ff03f00f303c000000c003c00c0c
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0c3cf0f30fc00c0f20fc8c323cf40fd3ccb303
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 11905903287
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000c0f20fcb00303c4ccc00c400c0000c00303003d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 20865903287
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c30ccc00c4cc00000c003c00c0c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff0c3c0ff0030cf40f20fcb303
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 23425903287
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7fcc00c43f1f333c0c3333c000000c003030fcc
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ffffc83f23fcb00333cbffd03c83fd33f7cfd3ff7cf2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 24705903287
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c33300313c00c0c0000c000c0030c
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff30303c83f2c00c0c3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 385911287
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300f40f230300003000031
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 385919287
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f00300f40f2cc0cc0c3c303000000c003c00031
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 456239287
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303c80ce000cc310000c0c00c400d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 456295287
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30303c803d0cf40ce0cc403130c4c0c00000c03c30f31
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 456319287
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c3033833d03cb0033cc4c310cc4f0c0000c0c00c403d
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 459439287
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00303c800e0338c310034c0c0000c0000c4032
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 459495287
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc4f0c00c4c310300cc00000c003c00c0c
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f30303c800e0cf40320cc830e
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 459519287
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3100f403130c43313300c0c0000c003c00f0c
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c3003830e00c833203c80ce
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 8142567287
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec00cc310000c0c00c40f2
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 11982567287
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338003c00cc310000c0c00c40f2
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 20942567287
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fc30c03fc00c0f2033b3030cc403130c4c0c00000c03c30f31
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 24782567287
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fc30c03fcc0c0cec00c0c33cc4c310cc4f0c0000c0c00c40f2
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 468967287
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c303c80cec00c03130c4c0c00003003c30f31
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 472167287
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c303c80cec00cc310cc4f0c0000c0c00c4f31
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 475375287
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c0f20c34332033833100c4c3130300000300cc03c30f31
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 475391287
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c33203c80ce00c4c310000cc0303030d
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 475399287
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f303030c0ce0cc80f2c00cf3130c43313c300003300c0c00c430d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 475415287
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3033833203cb0033cc403130c4c0c0000cc03c3030d
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 475423287
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3033833203cb0033cc403130c4c0c0000cc03c3030d
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 475439287
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f303033833203c80033cc403130c4c0c0000cc03c3030d
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 475471287
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d3cc7f3100c4c31f0c403d
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30fccec00f303fc380cef03830e3c38cce
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 475495287
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c0f20cf4332033833100c4c3130300000300cc03c30f31
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 475511287
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3033833203cb0033cc403130c4c0c0000cc03c3033d
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 475519287
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f303030c0ce0cc80f2c00cf3130c43313c300003300c0c00c433d
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 478567287
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c3033b0030c0cc313cc4f0c0000c0c00c40f2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 12014567287
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00c00f30c40f20000c0c00c40fe
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 20974567287
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc4f0c00000c030300cc
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cff0c303fb003cc0c03f
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 24814567287
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83313cc40310000c0c3c30c31
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3c00f303c30f3c3
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 500967287
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3c3c00c0f203fb3030cc403130c4c0c00003c03c30f31
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 1784167287
noncomputable def c733tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x832085bd8b20c8000862cab2000218b0ec8216f62c000ef5bd850003c96f614000000004000038002614000e85bd850ec8000862c
noncomputable def c733tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b2125bd8b0ecabd6f62c832af5bd8b2acabd6f62c3b20f5bd8b20c83d6f62c3b2a85bd8b20caa16f62cab2a85bd8b2ac83d6f62c
noncomputable def c733tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2939940173356) c733tlll c733tllr
noncomputable def c733tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab2a00498b2ac8001262c3b2a00498b20ca801262cab2b25bd8b0ec8001262cab2125bd8b0ecac96f62c832b25bd8b20c8001262c
noncomputable def c733tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cabd6f5b18320f5bd6c6ac83d6f5b13b2af5bd6c4003bd6f5b1000085bca040003d6f281000e00216c4ec83d6f5b1
noncomputable def c733tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c733tlrl c733tlrr
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252787349036) c733tll c733tlr
noncomputable def c733trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab2000496c6acac96f5b13b2000496c60c800125b1ab2125bd6c4ecac96f5b1000f25bd6c4ec8496f5b1832125bd6c60cac96f5b1
noncomputable def c733trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d8092eb080762debac26418b7aeb099562debac20000b794e08000010b79e832a00496c6aca80125b100000114e080002deb79e
noncomputable def c733trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016430929329) c733trll c733trlr
noncomputable def c733trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d8042e0fd956024b7d601d8000102d90600009236558b7adf58076024b7d66558092eb080762deb7d66418b7adf59906024b7d6
noncomputable def c733trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1956000094b6418092e0fd956024b83f6418000252d9562deb83f6558042e0fc0762deb83f6418b7ae0fc076024b83f
noncomputable def c733trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719598626879) c733trrl c733trrr
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719599938242) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2940640622001) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9496f7ade85bc125adeb021600200010000), (unpackWindows 11 3 5 0x156560ca9d95ab210640ec832ac641803b00038000), c733t⟩
theorem c733tlll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlll.values = true := by
  decide +kernel
theorem c733tllr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tllr.values = true := by
  decide +kernel
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2939940173356) c733tlll c733tllr (by decide +kernel) c733tlll_closed c733tllr_closed
theorem c733tlrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrl.values = true := by
  decide +kernel
theorem c733tlrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrr.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c733tlrl c733tlrr (by decide +kernel) c733tlrl_closed c733tlrr_closed
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252787349036) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trll.values = true := by
  decide +kernel
theorem c733trlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trlr.values = true := by
  decide +kernel
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016430929329) c733trll c733trlr (by decide +kernel) c733trll_closed c733trlr_closed
theorem c733trrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrl.values = true := by
  decide +kernel
theorem c733trrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrr.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719598626879) c733trrl c733trrr (by decide +kernel) c733trrl_closed c733trrr_closed
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719599938242) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2940640622001) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 5624167287
noncomputable def c734tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93b315c5970eccd17165c93b285c5970eccc57165ccb3315c5970003d1716143b3285c5970003a171614000000004000038002614000f15c58532cca17165c
noncomputable def c734tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb3315c56c64ecc5715b1000e00216c4003c5715b13b3315c56c40000002281000085c4a072cc801465c93b345c5970ecc801465c93b200519700004571281
noncomputable def c734tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490954286684) c734tlll c734tllr
noncomputable def c734tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb2545c6ee64e95171bb9cb2515c6ee64e94571bb93b2545c6ee72cc80145b193b200516c64ecd1715b13b3345c56c72ccd1715b13b3200516c4ec94571bb9
noncomputable def c734tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x749cb8df3280760297cca6658b8df329d962e37cca649cb8df328000010b89e0000b8ae2780000045382cb240052ee64e90014bb90000b894e080762e37cca
noncomputable def c734tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016028285881) c734tlrl c734tlrr
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024923057) c734tll c734tlr
noncomputable def c734trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76580a2e399927028b8e6749cb8ae398076028b8e666580a2e3999962e2b8e67658b8ae399d270297cca76580a5f3299270297cca01d8b8ae3999272e2b8e6
noncomputable def c734trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb2515c5cbe4e9457172fcb2485c5cbe4e9217172f3b2515c5cbf2c9000872f93a40021cbdd270000a2301d8000102d9270000a233b240021cbcec9217172f
noncomputable def c734trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003336476902) c734trll c734trlr
noncomputable def c734trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d8b8ae51d9962e2b9477658042e51d927010b947749c042e51e4e9001472f01d8042e51cec9001472fcb2545c5cbe4e9517172fcb240051cbd996010b947
noncomputable def c734trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19270000a53749c000294dd27028b9476658000294dd960000a5366580a2e51dd96028b947649cb8ae51dd272e2b94701d80a2e51d927028b947
noncomputable def c734trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033178556743) c734trrl c734trrr
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016113600303) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758254955722) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa51718ae285c4145ae2b021600200010000), (unpackWindows 13 3 5 0x49d9cb3276664e965923b24e9399273b2c665803b00038000), c734t⟩
theorem c734tlll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlll.values = true := by
  decide +kernel
theorem c734tllr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tllr.values = true := by
  decide +kernel
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490954286684) c734tlll c734tllr (by decide +kernel) c734tlll_closed c734tllr_closed
theorem c734tlrl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlrl.values = true := by
  decide +kernel
theorem c734tlrr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlrr.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016028285881) c734tlrl c734tlrr (by decide +kernel) c734tlrl_closed c734tlrr_closed
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024923057) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trll.values = true := by
  decide +kernel
theorem c734trlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trlr.values = true := by
  decide +kernel
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003336476902) c734trll c734trlr (by decide +kernel) c734trll_closed c734trlr_closed
theorem c734trrl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trrl.values = true := by
  decide +kernel
theorem c734trrr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trrr.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033178556743) c734trrl c734trrr (by decide +kernel) c734trrl_closed c734trrr_closed
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016113600303) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758254955722) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 9464167287
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c313cc43f13330fcc0000c0c3c30031
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c303fb003cc0f3c3
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 14584167287
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec8d57562c8b2200498b0ec8c97562c8b2325d58b0003d56f614000000004000038002614000e85bd850ec8800862c
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b2325d56c62c880125b1000f25d56c400380085b100000008a04000216f281000155bca04ec880125b1
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390373127724) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1916024bac60000042de780002eab79e01d8092eb180000045382000f55d56c4ec8d5755b18b2355d56c40002de5382
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6458baae35d916000094b6458092e35c076010b8bf6458baaeb18076000040b6458000248c0762eab8bf
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31724321478) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390360544689) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x155d64ba8012aade85bd755824b021600200010000), (unpackWindows 6 3 5 0x22c89d91645803b00038000), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390373127724) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31724321478) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390360544689) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 22264167287
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c3133c4fcc0000c0c3330031
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3fe03c83f203fb003
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 3067367287
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f2c00c43031cc0c4f0ccfc333300c00000300c0c3300031
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cc0fef03f8c0033cfcbf3f200fc833f2ccfc800fe
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 15867367287
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c43031cc0c4f0cc00000300c0c333f0cc
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ff03f8c003300fc00fe0cfc8f3f2fcfc8c0fe
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 510567287
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f3c3cc0c0fec00f0c33cc4c310cc4f0c0000c0c00c40f2
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 532975287
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c00c70c0f300c0c0c033000003000f003f00
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f30330c8f323cc4c0d3c340f2
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 536175287
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7cc03030f0ccc03f000003000f0030c0
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f30330c8f323cc4c0d3c340f2
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 539375287
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4c0c3303cc03c33f000303c000003000cc030c0
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c303c80cec00cc320cc830d3cc4c0d3c34f32
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 542575287
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c00c7cc0fc030c03030300cc00c000003000f000f00
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f00303c80ce0c0c03230c8c0d3cc400d3c34f32
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 564975287
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c00c7fc00f033c03033f00c303c000003000cc03cc0
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c303fb003cc0cc323cc8c0d0cc4f313c340f2
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 574575287
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4c0c3c30fc00f033c0ff00cc003030c0cc00000c003c00fc03cc0
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3c30c3c3c00c0f203fb3030cc8f0d30c8c0d0cc4f310c34f32
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 513815287
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cc32303403203c8c0c00c7c000000c00003000d
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 513823287
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033034c3203c80310003c00303000d
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 533031287
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80f200380310003c003030c0d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 536231287
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80f200380310003c003030c0d
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 542631287
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c0f200c8c3200380310037c000000c003030c0d
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 565031287
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c40c00003c00fc03cc0
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0c0f23c34c323cc803e
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 571431287
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80f200f80310003c003030c0d
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 574631287
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d3030f0c00c7f003303c000000c003c03cc0
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c03ec00f3030cc8f323c3403230c80f2
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 1793839287
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f2c00c0310003c003030c0d
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3073839287
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f2c00c0310003c003030c0d
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 4353839287
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003003c0f200c8c32000c0310037c000000c003030c0d
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 5633839287
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003003c0f200c8c32000c0310037c000000c003030c0d
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 8193839287
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f2c00c0310003c003030c0d
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 9473839287
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f2c00c0310003c003030c0d
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 10753839287
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003003c0f200c8c32000c0310037c000000c003030c0d
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 12033839287
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003003c0f200c8c32000c0310037c000000c003030c0d
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 14593839287
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300300fc0f200c8c32000c0310037c000000c003030c0d
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 17153839287
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2c00c0310003c003030c0d
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 20993839287
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c40c00003c00fc03cc0
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303c30c0f23c34c323ccb003
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 23553839287
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2c00c0310003c003030c0d
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 24833839287
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d3030f0c00c7f003303c000000c003c03cc0
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03fc00f303030cf3203c8c323c340320cc8003
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 533063287
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03cc03f03f000003c000c00cc0
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c7c310c30f0c00c7f31
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c768tll c768tlr
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f3033f3b003030ccce3cc80f230c8c3d0cf4f3d0cc83ce
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 536263287
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4ff1fcc7c310cc4cf13c33fc03033f000003c00f300031
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cf0f0030f38fcecc0cf3203c8f3d30f433d30c8cce
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 568263287
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40310003c003033c31
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbc323ff7ffd30c80f2
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 533079287
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403100f400c0000c00f000c0c
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300cc0e30c80f20038003
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 536279287
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc0e03c800ec00c03d30f4c0c0003c0000c4c32
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 1793895287
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203cb00303300310003c003030c3d
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 3073895287
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203cb00303300310003c003030c3d
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
