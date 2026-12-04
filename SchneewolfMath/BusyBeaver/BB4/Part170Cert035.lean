import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2491M : Machine 4 := unpackMachine4 23885765397
noncomputable def c2491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0300c0c330303c0c30030300c000c0033000033300c
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc083c02cf008fc020c00b300230c3000f1033c4f002
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c2491tll c2491tlr
noncomputable def c2491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c0ecf038330ecc308300e3cc0800c20c30b300e
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fcc333303cc003f330cc3c330c0cf3033030cf3c33
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c2491t⟩
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tll.values = true := by
  decide +kernel
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trl.values = true := by
  decide +kernel
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 845813437
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd300f000f1033c43330000c3303000cc33330
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3ccc38c033303cf300e3333730020c038330e
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 845829437
noncomputable def c2493tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c03f30cfcc330f0cf0c03330000c33030030c33330
noncomputable def c2493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd33cf000f130334cc3ccffc0c03c030f0c33c
noncomputable def c2493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c2493tll c2493tlr
noncomputable def c2493trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f020cc0b33020fc0b3c0230f34cfcdcc0080302
noncomputable def c2493trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33300cccc3330ccc300ecf30b33c2cff083c0e
noncomputable def c2493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2493trl c2493trr
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2493t⟩
theorem c2493tll_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tll.values = true := by
  decide +kernel
theorem c2493tlr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tlr.values = true := by
  decide +kernel
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c2493tll c2493tlr (by decide +kernel) c2493tll_closed c2493tlr_closed
theorem c2493trl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493trl.values = true := by
  decide +kernel
theorem c2493trr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493trr.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2493trl c2493trr (by decide +kernel) c2493trl_closed c2493trr_closed
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 845829537
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd330f0cf3c003c43cf0000c00c300c3c0c03c
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf330f038c033330cf33c2cf0080f02cfc08300e
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 845765557
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cfcf13008c0e03c70f100c003cc0f0cf1
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 845765577
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3080cf1cc00830c200cf0c33c000c00330300f000f1
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3ccc38c033303cf300e0f30b3cc20c038330e
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 845765597
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3f03b033c3cf0f1300b03c00c003c03c4c0e
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 845973217
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400f1033c4c00d00cc03330000c03030cc0c33330
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cf330e300ccc0f30c03b300e03334cccdcc008330e
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 8525997217
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c300e300cc30330c0373002000c000f130034f002
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 21325997217
noncomputable def c2500tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d00034c00d0c03400f1000c000f00c3c003f1
noncomputable def c2500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c02cc008f0020f00803cd0f0340f0d33c343002
noncomputable def c2500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2500tll c2500tlr
noncomputable def c2500trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c0383c0e0c33833c20fc0b3f023fc0b33c2
noncomputable def c2500trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3f33ccc003f300fc3c330c0cc0c33330cc0f33
noncomputable def c2500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2500trl c2500trr
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2500t⟩
theorem c2500tll_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tll.values = true := by
  decide +kernel
theorem c2500tlr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tlr.values = true := by
  decide +kernel
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2500tll c2500tlr (by decide +kernel) c2500tll_closed c2500tlr_closed
theorem c2500trl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500trl.values = true := by
  decide +kernel
theorem c2500trr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500trr.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2500trl c2500trr (by decide +kernel) c2500trl_closed c2500trr_closed
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 3406053217
noncomputable def c2501tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ce58033fb20b9600d1ec8ce580347b200561b6bec8000000006000006eef180000a036eec0b9600cfec8
noncomputable def c2501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17268f72c4b9c99fdcb1ce7267f72c4002ed7dcb100006ddde572c90000a990158001b69405c99fdcb1
noncomputable def c2501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98448001) c2501tll c2501tlr
noncomputable def c2501trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c9b6b67664aa0000c08002800060e000bbbbd83b2c900068edce7268f72c72c900067d52b24036d774ac48000302
noncomputable def c2501trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce58001a51f396000693f01586dde4fc0560000483ce72033d9d8b9c80d1676ce7203459d8b9600db92f
noncomputable def c2501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797925242486) c2501trl c2501trr
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797951909041) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1b66ddc068eeef019e6dac0030000), (unpackWindows 9 3 5 0x67392e7202e72c9672c2e5802b00028000), c2501t⟩
theorem c2501tll_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tll.values = true := by
  decide +kernel
theorem c2501tlr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tlr.values = true := by
  decide +kernel
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98448001) c2501tll c2501tlr (by decide +kernel) c2501tll_closed c2501tlr_closed
theorem c2501trl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501trl.values = true := by
  decide +kernel
theorem c2501trr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501trr.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797925242486) c2501trl c2501trr (by decide +kernel) c2501trl_closed c2501trr_closed
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797951909041) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 4686053217
noncomputable def c2502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad9b66a0aab820d9a872ae08366a2eab820d9a82a9c08366a1ca7020d9a800000000600000366d180000159b4602ea7020d9a8
noncomputable def c2502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4db3695000a03566a000000032810001368ca05cabb66d9a8729cd9b66a2ea7366d9a82aaed9b66a2eabb66d9a8
noncomputable def c2502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732080560552) c2502tlll c2502tllr
noncomputable def c2502tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15754db3bb955d506ceee40554db3bb9539536ceee405541b3bb90154001aa954e50010bb955d40042ee54e541b3bb9
noncomputable def c2502tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e539536cdb755754db36dd2a920000c0957541b36dd55d40041b7405541b36dd539506cdb740554db36dd
noncomputable def c2502tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861321437) c2502tlrl c2502tlrr
noncomputable def c2502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27997845) c2502tll c2502tlr
noncomputable def c2502trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aae0835538aa7020d54e729c083553aea7020d54eba9c0002109cab8000842000b59b5439ca7000081a729c000210aeab8000842
noncomputable def c2502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca7566d54e72aed9b553aeabb66d54e2a9d59b553aea7366d54ebaae0835538aa7366d54e729cd9b5538aabb66d54e
noncomputable def c2502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970184181070) c2502trll c2502trlr
noncomputable def c2502trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15750010737ba9c0355538055000048353940041cdcaa700d554e2aaf59b5539cabd66d54ebaaf59b5539ca700d554e
noncomputable def c2502trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14e5000675701546acdcdd4e51ab373755d46acdcdd4e54db3737539506cdcdd57541b3737015536cdcdd5754db3737
noncomputable def c2502trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22885906231) c2502trrl c2502trrr
noncomputable def c2502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206015276366) c2502trl c2502trr
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728159502) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x6a9ab39b6706cc008566d6cda08340030000), (unpackWindows 11 3 5 0x1755dcab9557ba9ce538aa72aea539402a80028000), c2502t⟩
theorem c2502tlll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlll.values = true := by
  decide +kernel
theorem c2502tllr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tllr.values = true := by
  decide +kernel
theorem c2502tll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732080560552) c2502tlll c2502tllr (by decide +kernel) c2502tlll_closed c2502tllr_closed
theorem c2502tlrl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlrl.values = true := by
  decide +kernel
theorem c2502tlrr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlrr.values = true := by
  decide +kernel
theorem c2502tlr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861321437) c2502tlrl c2502tlrr (by decide +kernel) c2502tlrl_closed c2502tlrr_closed
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27997845) c2502tll c2502tlr (by decide +kernel) c2502tll_closed c2502tlr_closed
theorem c2502trll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trll.values = true := by
  decide +kernel
theorem c2502trlr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trlr.values = true := by
  decide +kernel
theorem c2502trl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970184181070) c2502trll c2502trlr (by decide +kernel) c2502trll_closed c2502trlr_closed
theorem c2502trrl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trrl.values = true := by
  decide +kernel
theorem c2502trrr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trrr.values = true := by
  decide +kernel
theorem c2502trr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22885906231) c2502trrl c2502trrr (by decide +kernel) c2502trrl_closed c2502trrr_closed
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206015276366) c2502trl c2502trr (by decide +kernel) c2502trl_closed c2502trr_closed
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728159502) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 5966053217
noncomputable def c2503tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1578ca040001b357958754036770150600d9dc00000000ca04b7500d9dc0bdd4036770000280d9aa80000000060000066af18001540367703b7500d9dc0
noncomputable def c2503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aa81b3beb12aa0001b33550e9b3bba92aa06cefac6ea81b3beb1bdee6ceeea7b7b9b3bba9000a6ceeea405b9b3bba92dee6ceeea61db9b3bba9
noncomputable def c2503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817041573) c2503tll c2503tlr
noncomputable def c2503trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xedee03655ba1db80d956e016e03655b8b7b80d956ebdee03655b99098000302000a0001438aa48000302eaa0001b3360c80006ccd54260000c08002e6af50e
noncomputable def c2503trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21d500068675418001a19cb750006867bdd4001a19fb7500068678320000266c0551b3583f0154000120eea8000099beaa0000266caa800d9657
noncomputable def c2503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1447002215790) c2503trl c2503trr
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206193114317) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd9366b9abc0030000), (unpackWindows 18 3 5 0x150ec3b7edef7bdcb7b80b78321d542ea8155054190eabb755eea2dd402a80028000), c2503t⟩
theorem c2503tll_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tll.values = true := by
  decide +kernel
theorem c2503tlr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlr.values = true := by
  decide +kernel
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817041573) c2503tll c2503tlr (by decide +kernel) c2503tll_closed c2503tlr_closed
theorem c2503trl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trl.values = true := by
  decide +kernel
theorem c2503trr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trr.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1447002215790) c2503trl c2503trr (by decide +kernel) c2503trl_closed c2503trr_closed
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206193114317) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 8526053217
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f103fc4c03d0c3c003f0000c033300fcc00ff0
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fcecc008300e0cf38c033
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 11086053217
noncomputable def c2505tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d030f403f103fc4003d0f3c00ff0000c000f00c3c000f1
noncomputable def c2505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0b3c020cc0b33020c00b300230cf4cf3d00ff43c02
noncomputable def c2505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c2505tll c2505tlr
noncomputable def c2505trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce300cc30ce0f33833cecff08300ecc30b3cc2ccf083c0e
noncomputable def c2505trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf3303cc30f30ccccf333003ccf0f
noncomputable def c2505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c2505trl c2505trr
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2505t⟩
theorem c2505tll_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tll.values = true := by
  decide +kernel
theorem c2505tlr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tlr.values = true := by
  decide +kernel
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c2505tll c2505tlr (by decide +kernel) c2505tll_closed c2505tlr_closed
theorem c2505trl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trl.values = true := by
  decide +kernel
theorem c2505trr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trr.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c2505trl c2505trr (by decide +kernel) c2505trl_closed c2505trr_closed
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 17486053217
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd03fc4c03d30ff43ff0cffc330f0000c030f003fc000f1
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 21326053217
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff1300f40ff0000c030f00cfc03ff0
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc3fcecc008300e0cf38c033
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 23886053217
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3083cc200ff4033d03cf7300203fc400f100fc40cf0000c030f003fc0c03d
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fcc33f33cfcccff300cc33ce0ff3830ce0ff08300e0f338c03f
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 2) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 2) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 2) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 846061217
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cf03d3008c0e33c7cf100c00f1c3c403d
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 846069217
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e300cc30c2033083cc2300f4033d000c00331003c73002
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 846077217
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3f03b033c3cf03d300b0f100c00f100f4c0e
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 8526261217
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0c003100c303030c00f1
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc0ec0cc00ff334c0203370cd3334c0e
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 8526269217
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0c00f100c303030c30f1
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c033c0cc00fc038c0ef334c02003bc0e
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 8526277217
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003cc0e3337ccd300bc0e
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 8526293217
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033400f1033c400cd00cc03330000c03030cc0c33330
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003cc033303ccccf3cc038330e3333730020c03b330e
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 8526301217
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0800cdcc00b3c020f0c00331000c03030030c000f1
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030f300cccc33cc308300e0f038c333
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 8526309217
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0b3c0200c083302003c400cd000c030300f0c33002
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f0303ccc0f030cccc330c0383c0e300ccc333
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 8526317217
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30b3002cf00b33020f0c000f1000c03030030c000cd
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030f330cc03330c0383c0e300ccc333
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 8526349217
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003cc0e33f7cfd300bc0e
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 8526373217
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3003cc0cf0cf3b30020c038c033003f400f103fc43330000c0303000fc00cfd
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 8526381217
noncomputable def c2521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1f0c0f3000c303030c3f30
noncomputable def c2521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd3fc7ff103f7cfd
noncomputable def c2521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2521tll c2521tlr
noncomputable def c2521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bf0e333bcce303bc0e3c08cc23f08f0e
noncomputable def c2521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c30fcc3f0cfcfcc00fc0cf333c3cf00f
noncomputable def c2521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2521trl c2521trr
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2521t⟩
theorem c2521tll_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tll.values = true := by
  decide +kernel
theorem c2521tlr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tlr.values = true := by
  decide +kernel
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2521tll c2521tlr (by decide +kernel) c2521tll_closed c2521tlr_closed
theorem c2521trl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521trl.values = true := by
  decide +kernel
theorem c2521trr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521trr.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2521trl c2521trr (by decide +kernel) c2521trl_closed c2521trr_closed
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 8526389217
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c20cf0b3002cf00b3f020f0c000f1000c03030030c000fd
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303c0f0f330cc0f330c0383c0e300cccf33
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 8526397217
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c30ce300cc03f3003f73002000c03030003c4300e
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 9806293217
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c300e300ccc00f000373002000c03031003c4f002
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 9806373217
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f0c03c30ce3c008300e300cc03f1000f43031000c000f0003c73002
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 14926293217
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd003c40cf1303343330000c3303000cc33330
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f300ccc0f3333cc330ecc008300ecc03b330e
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 14926309217
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fc0c3f300cc33020c0380c33cc008c0cd033343330000c33030003c40302
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 14926381217
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fcccec3f4c02303bcce
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 14926389217
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0f33300fc300e03f083fc2300cf3002303f40ffd0ffc00030cc0c033f0003c433c2
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 14926397217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303b0fd300b0f100c0c3003c40fd
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff300ff3f3f33b0330fccff3
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 21326261217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cf000c70f000c00f033c00f1
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec0cffcd300b3cdc3343cd3f34c0e
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 21326269217
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef33b03330380ce3f37fcd300b0ce
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 21326277217
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ff1ffc43f103c70f1cfc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f38ccef338c023f37fcd303bfce
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 21326293217
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf340ccd3333400f10f3c33cf0033c430f00fcc33f30cccc0003000cc0333003cc330f0
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfcc03f30cfcccf3300ccc0f330fcf30ce0fc3b3f0e0cc3b30020c03b300eccc3b3cce
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 21326301217
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400f100fc43cf0000c030f0033c00f31
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfcc03f03cfc3cce0cf08300e0c338c033
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 21326309217
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0b3f02cc00b3c0203c0800f100fc430f0000c000f00f3c003cd
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330fccf3f33cccc03f030fcc033030cc30ce0c0383c0e0f338cc33
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 21326317217
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00803f100f343cf0000c030f0033c000f1
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfcc03f03cfcc0330c03830ce0f3380f33
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 21326349217
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f133c3cf000c00f0c3c00f1
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffccec0cc03f3008c0ecff4ffdfff4cce
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 21326373217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003c40ff100ff40ff0000c030f00cfc03ff0
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffcc0330c03833ce0ff38c03f
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 21326381217
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43fdcfc70f10fc4ff1ffc3cf03fc30f000c00f033c00f1
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc03fff3b033c0fcccef338c023ff7ffd3038fce
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 21326389217
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c200fc403fdcc0083cf0000c030f0033c000f1
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03cccc03f03cfc3cce0ff08300e0c338c033
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 21326397217
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00803fd03ff43ff0000c030f00cfc000f1
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc0ff30cf383fce300ccc03f
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 22606245217
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc0ef03b03333c7cf100c00f1c3c4c02
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 21326597217
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337ff133373f1c3c43f13fc7ff0cfc0ff0f3c0030f0c0cf00fc00f1
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fffcec0cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 846613257
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccccd30c8c0ecc300f100c3c300c330f1
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 846613277
noncomputable def c2546tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c30030cc0c30300c3ccc3f330cc030333030cc3c33000cc00030cc0c0f030c0cc33330
noncomputable def c2546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4f30c0cc33330cfcc330cf1
noncomputable def c2546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2546tll c2546tlr
noncomputable def c2546trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f2003cb00f2300c8fccdff33730320f334cccdf33340ccd0c33730cdc33373ccd
noncomputable def c2546trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3f03ccccf3300ccf30efcc38c0f30cc38300ecc038ccf2033cb0cf2f33cb330e
noncomputable def c2546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2546trl c2546trr
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2546t⟩
theorem c2546tll_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tll.values = true := by
  decide +kernel
theorem c2546tlr_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tlr.values = true := by
  decide +kernel
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2546tll c2546tlr (by decide +kernel) c2546tll_closed c2546tlr_closed
theorem c2546trl_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546trl.values = true := by
  decide +kernel
theorem c2546trr_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546trr.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2546trl c2546trr (by decide +kernel) c2546trl_closed c2546trr_closed
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 846613297
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303ccccd30c8c0ecc300f100c3c300c330f1
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 846613337
noncomputable def c2548tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1931981f89f300001607e27cc0531981f89f3014c64f7207cc1931929a81f300001437207cc193193dc81f303134400003ca0c4d700000a0c0053000dc8090000081f503000000000000c00c247000003000000227d40c00531929a81f30
noncomputable def c2548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x531a81f8994c64c6a07e26514c240003707400007207d41500001f89f505593130003dc450000000031404c64c00f7204c64c4c000a6970c4d700000a3c14c6627e27cc1931989f89f3031930029a813000007d40c501
noncomputable def c2548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23789608752) c2548tll c2548tlr
noncomputable def c2548trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x53193dc80c7e14c64372031f993190dc80c7e14c64a6a031f993130000d77264c4c000f5dc9931929a80c7e0001627d43038000500000c0e0001607d43038c64c7e27e26531931c81f8994014c7e27e26514c2400001c0993130002916a
noncomputable def c2548trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31931c81f662cc64c7e27d98b3193003dc4e0cc64c00a693833193000dc4e0cc64c6a07d98b00531c81f654c014c0000090300531a81f654c531989f88c7e14c6607e231f9931981f88c7e64c6627e231f8014c7e27d953
noncomputable def c2548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 443211596696702) c2548trl c2548trr
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1427842261605) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x227e281f88f7200dc80a6a07e27dc81f6a07c03dc00370029a89f5207d40003c000a0000c0000), (unpackWindows 8 3 6 0x64c64531964c4cc64c005305309000140000), c2548t⟩
theorem c2548tll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tll.values = true := by
  decide +kernel
theorem c2548tlr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tlr.values = true := by
  decide +kernel
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23789608752) c2548tll c2548tlr (by decide +kernel) c2548tll_closed c2548tlr_closed
theorem c2548trl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trl.values = true := by
  decide +kernel
theorem c2548trr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trr.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 443211596696702) c2548trl c2548trr (by decide +kernel) c2548trl_closed c2548trr_closed
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1427842261605) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 846613357
noncomputable def c2549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e5a01ce760b9680039d8555a01ce7600550076d24000000006014938000180000167406000554e76d54
noncomputable def c2549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13b3a05400000032810000e80ca040028e767642e5a39ce761556ce739d82e5b39ce760002ce76764
noncomputable def c2549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466343832024) c2549tll c2549tlr
noncomputable def c2549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a920000e08aaace73b35017339cecd4aaa8e73b35000a3b6b2a4002cedaca9017201cecd405c8e73b35
noncomputable def c2549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1553b3ab0c05cce766ea0154000120c05c80766ea000b6741438aaa8e766ba2aab39d9ae805c8e766ea
noncomputable def c2549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2549trl c2549trr
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731352415005) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273b0e7600ed39cc7398073b3a13b380018000), (unpackWindows 6 3 5 0x5c9555015455240028000), c2549t⟩
theorem c2549tll_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tll.values = true := by
  decide +kernel
theorem c2549tlr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tlr.values = true := by
  decide +kernel
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466343832024) c2549tll c2549tlr (by decide +kernel) c2549tll_closed c2549tlr_closed
theorem c2549trl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trl.values = true := by
  decide +kernel
theorem c2549trr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trr.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2549trl c2549trr (by decide +kernel) c2549trl_closed c2549trr_closed
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731352415005) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 846613377
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd003c40cf10c334f33000c300330000c0f0300ccc0c30c
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30cc3b330e300cf3c320c0380c32cf33730320f0cb300e
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 846613457
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03bccdf3c4ccd30cb0f1fcf00f1ccf0030f0c033c3cf0cf1
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 846613477
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf033c00c3c30f0f333c
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2303bc323337ccd30c8cf2
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 846613497
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03333ccc0ef334c32f03b0f1fcf00f1ccf0030f0c033c3cf0ccd
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 846613557
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf1ff3c40cf10f3c73cf130cf3c33c000c0f03000cf000f1
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cff30e300ccc0f3cc038330ecc33730320c038f30e
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 846613597
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc03830cdcc337303230cf3c33c000c0f03000cf000f1
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3303cfc0f33cc3bf30e300cc0cf3
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 846621217
noncomputable def c2556tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16237bdf20b5880037c8016201bdf20058bdf27b0000000006014938000180016237c9ec0058c9f27b0
noncomputable def c2556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x127c98540003e4c6150000f7c9854000498c281016327bdf20058be4f7c80000000ca040003e4c281
noncomputable def c2556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23821481928) c2556tll c2556tlr
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154000120c002c9f28b2016a01ca3680028df28b2000a0001438002be4c8b2000af7ca2c80028df2655000b27be514002be4f945000a37be5140550072b25000a395aaa405a806f945000af7be514aa48000382
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731352414493) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93e4f7c86f900727c9f27bdef78def00def9300018000), (unpackWindows 5 3 5 0xb5015455240028000), c2556t⟩
theorem c2556tll_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tll.values = true := by
  decide +kernel
theorem c2556tlr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tlr.values = true := by
  decide +kernel
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23821481928) c2556tll c2556tlr (by decide +kernel) c2556tll_closed c2556tlr_closed
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731352414493) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 846629217
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303ccc0e0c3b30ec3c4ccd00c3c3003c4c32
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 2126637217
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f3338c32303b033cfc70f10fc40f000c3c3003c4ccd
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 3406637217
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ec0cc30fc3c4ccd00c3c3003c4c32
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 5966637217
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cc0ec0cc0f3c3c4ccd00c3c3003c4c32
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 9806637217
noncomputable def c2561tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ec6318d02dfa000e34005e80718d0017a38c6340099c634db8000000006014938000180026638d36e0099ee34db8
noncomputable def c2561tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c69ba4d00011a39854aa48003a1d000a3a62ea4000468e281017b4dc634005ec69b8d00000000ca040006e98281
noncomputable def c2561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25482696912) c2561tll c2561tlr
noncomputable def c2561trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c634eba000a0001438004c68e9b2000a38d3ae8002d371a75000a38c69d4002c631a75000bb8c69d4aa48000382
noncomputable def c2561trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e3475f0001b8d1c5c0550074c2700014dd309c00051cc483016e01d3b88002d374ee20154000120c0004634717
noncomputable def c2561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786648762) c2561trl c2561trr
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562309749) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x234dd374dc6918d071a0074a6e3b8c63188e3100e31a380018000), (unpackWindows 6 3 5 0x5b80aa2a9200240028000), c2561t⟩
theorem c2561tll_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tll.values = true := by
  decide +kernel
theorem c2561tlr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tlr.values = true := by
  decide +kernel
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25482696912) c2561tll c2561tlr (by decide +kernel) c2561tll_closed c2561tlr_closed
theorem c2561trl_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561trl.values = true := by
  decide +kernel
theorem c2561trr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561trr.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786648762) c2561trl c2561trr (by decide +kernel) c2561trl_closed c2561trr_closed
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562309749) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 12366637217
noncomputable def c2562tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9cbe177c00272f7bdf0009cddef7c002730bbdf0009c806f7c00000000060149380001802cf2000df0009c8def7c0
noncomputable def c2562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c2ef865001237be194004bdef865001377be194aa4800381d0272f7c2f4009cddf0bd00000000ca04059806f865
noncomputable def c2562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42024766416) c2562tll c2562tlr
noncomputable def c2562trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500004830012f7c3348004ddf0cd200130bc33480598070cd22a920000e08002800050e0012f8532c80048df0cd2
noncomputable def c2562trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df0a4f000177c289c00042f0a27000a38526ac0550070a270000f85120c0005e144830000f85185c0003df0a27
noncomputable def c2562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69780611) c2562trl c2562trr
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1273067621) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f0bbe1485e177c1ef80df000e10bbeef7bdef1bde01bc0018000), (unpackWindows 6 3 5 0x5980aa2a9200240028000), c2562t⟩
theorem c2562tll_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tll.values = true := by
  decide +kernel
theorem c2562tlr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tlr.values = true := by
  decide +kernel
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42024766416) c2562tll c2562tlr (by decide +kernel) c2562tll_closed c2562tlr_closed
theorem c2562trl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trl.values = true := by
  decide +kernel
theorem c2562trr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trr.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69780611) c2562trl c2562trr (by decide +kernel) c2562trl_closed c2562trr_closed
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1273067621) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
