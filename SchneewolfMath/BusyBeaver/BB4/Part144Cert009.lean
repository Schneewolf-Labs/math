import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c765M : Machine 4 := unpackMachine4 7683108457
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa6a806c92caca20000c30002b16e30caca2c5b8c90000316e18000000000600a628000180898a0000600002800030c
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb70ca0651300002810000000ca0626ab16e4c829aae4b24b226ab92c92c29aac5b93200530000281
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2365051029804) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14cb725954053258bab9944c962eae40530d8bab9944c000d854d5900038b13564b7262c65130d8bab9
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3564962dd1c000258b7173564362dd1eb28b92c59a000a01b166ab28806c59a000ae4b16680000d8b717
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2547768923733) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22280156693) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x62dce4b0036258b1b16b7240018000), (unpackWindows 8 3 5 0x89aa5354d595651944c02980028000), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2365051029804) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2547768923733) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22280156693) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 9027108457
noncomputable def c766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10fec2db0086c30fec8021b8c3fb200043fb0b1c00000000600aa28000180000a00014300028e0fec8
noncomputable def c766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1187f60d40550003815000107f6054000000328145ab0c3d5d116ae30f57401540000a0400041f2281
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196834223476) c766tll c766tlr
noncomputable def c766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfec368800461f26d90000fec0e0808b41fdac1b55438630f6d554318c3db5558c630f408b61fdac1
noncomputable def c766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22d8c3e55c0000e0f917022d0c3e55c000760740345aa3861ea916ac3187aa45ab8c61ea8000761b403
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671549354) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115193928765) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc3fb07f718c43181c30fec0038630f861e383c0018000), (unpackWindows 6 3 5 0x8b22d5015400200028000), c766t⟩
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tll.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlr.values = true := by
  decide +kernel
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196834223476) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trl.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trr.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671549354) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115193928765) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 9091108457
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c33030cf0c33f30
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4033130cc4c031cffc0300c0f030cc31
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cccd00f340f0d000340c0d00c34c0cd
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c00c30330c0f32000c80c320ccc83f32
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 9219108457
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc4300c300c40c310fcc030f0000c330300ccc03cf0
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c0cc300c3c0f0f00cc83332303340ccd00f340f32
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 9411108457
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c0ccf0ccc8c0cd00f340f3200cc4300c300c430f0000c330300f3c000f1
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 9475108457
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf03cc80cc300cc8c0cd00f34333200cc4300c300c430f0000c330300f3c000f1
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 9539108457
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc4c031330c4300cccfc33ff00f0303cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf00c0c0cc30000c0f320fcc80c0333f3403cd30f34c0cd33cc400f1333343332
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 9859108457
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c33030cf0c33f30
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4033130cc4c031cffc0300c0f030cc31
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333230f34cfcd000c8cccd000340c0d3033403cd
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c330f0fc3c300f0fcc800f3033cc3c0f
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 9987108457
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310c03033cc300c43cf0000c330300c3c003f0
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0f32033cc03cd03fc4c0cd333343332
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 10051108457
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c33030cf0c33f30
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331300c4cc3100cc430cccffc0300c0f0303ccc
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd33c34c0cd33334cc0d003c403f130034c30d
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0fcc80cf30033c333233f3430320f0c80f32
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 10115108457
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c03100cc43cf0000c330300c3c0300c
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0cf303fcc03f200f34333203cc80ff2
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 10179108457
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f303fcc0f3200f343332033cc00f1300c403310f3c00030cc0c030f00c030c0cd
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 10307108457
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c003300c3030cf000c0c303cc0ff0
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4331ccc40313c30ccc3f33031
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f3730d0fc73f1c0340cd
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ccc3033c0c30ccb3323ccb0c3
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 10371108457
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0373f100340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ccc3033c0c3ccc8f32c30cc3200cb0320f3730d03370cdcf34332
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 10499108457
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccb0320f373cd00c8c32
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033f00fc30ccc3003c30f
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 10627108457
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cc33330c300c4300c000c3303000cc3300c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccfcccc80cc30333c0332033c4ccf1303343332
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 10691108457
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf03cc80cc300cc8c0cd00f34333200cc4300c300c430f0000c330300f3c000f1
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 10755108457
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03320ccc80cc3300c400f1000c330300c030c0cd
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 10819108457
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f003300c303ccc8f32c0c8c320cc8003
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00f030f0c3330f00f
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 10947108457
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7330c300c7300c000c330300c030330c
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333c0cf30333c3332333c4c0cd00ccb3332
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 11267108457
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc0ccf00cc8c0cd333343332003c433cc300c403f0000c330300c0300ff1
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 11331108457
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc43ccc0c0303c0c0c330c031
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c786tll c786tlr
noncomputable def c786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0cf30033c33320c0c83c3200cc83f32
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trl.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 11395108457
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30333c0ff20ccc803f2033cc00f130334300c000c33030300c40332
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 11459108457
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c788tll c788tlr
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3cff30fcf3f3033f0f33cc80f30cc83cdcf34c32ccc8cf3
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 11587108457
noncomputable def c789tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c789tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33c0c0c3300ccfc0ff00030c0c
noncomputable def c789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c789tlll c789tllr
noncomputable def c789tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c4fccfc30cccf333fcc
noncomputable def c789tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c789tlrl c789tlrr
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c789tll c789tlr
noncomputable def c789trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c83cdcc340cdc3373cd
noncomputable def c789trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fc030c0f0033ccbf32000cc03
noncomputable def c789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c789trll c789trlr
noncomputable def c789trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03ccc3fc0c0c3c30fcc3
noncomputable def c789trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333ff0f0c3f30f3c3c0cf
noncomputable def c789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c789trrl c789trrr
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789tlll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlll.values = true := by
  decide +kernel
theorem c789tllr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tllr.values = true := by
  decide +kernel
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c789tlll c789tllr (by decide +kernel) c789tlll_closed c789tllr_closed
theorem c789tlrl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlrl.values = true := by
  decide +kernel
theorem c789tlrr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlrr.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c789tlrl c789tlrr (by decide +kernel) c789tlrl_closed c789tlrr_closed
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trll.values = true := by
  decide +kernel
theorem c789trlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trlr.values = true := by
  decide +kernel
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c789trll c789trlr (by decide +kernel) c789trll_closed c789trlr_closed
theorem c789trrl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trrl.values = true := by
  decide +kernel
theorem c789trrr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trrr.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c789trrl c789trrr (by decide +kernel) c789trrl_closed c789trrr_closed
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 11651108457
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc0343f1ccc40f1c3c73f1
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c0c8c320ccb3cd03370cd0f34032
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ccc3033c0c30c0f3033c0f0c3
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 11779108457
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd0f373cdc03730d03c70f1cfc40cd
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c791tll c791tlr
noncomputable def c791trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f3033c0c0c3c00cc03ccc8f32000c303
noncomputable def c791trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcc3c0cfc33f00f0f0f3c3003c30f
noncomputable def c791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c791trl c791trr
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791trl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791trl.values = true := by
  decide +kernel
theorem c791trr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791trr.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c791trl c791trr (by decide +kernel) c791trl_closed c791trr_closed
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 11907108457
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0ccf3c333f0cffc33330cfcc00c30000c33030cf0c330f0
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0ccf33f3433320fcc8c0cd33334cf31330c4c331003c4c3cd
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 11971108457
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc4300c300c40c310fcc030f0000c330300ccc03cf0
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf03cc803030330c0332303340ccd00f343332
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 12035108457
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30333c03030ccc83f320030ccfcd030c8cccd003c4c0cd30f340332
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 12099108457
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cf3230c8332ccc8003
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00f030f0c3330f00f
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 12291108457
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150000dc56934000371501500000a0693400002810000000ca06f49800040c01ee01ba8b2682800018000000000600a828000180000a0001032edb806ea2c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1eee5c1b4eedbb9706d30000372e05cf7a0dcb84f6de8372e13c002806e5a2bd2601b9688f768dcbbc16de8000e6e40038dcbbc16dda372ef040003970383
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063541291449) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xdc372c0018000), (unpackWindows 12 3 5 0xbb6e03ddb7a1ef4bd26dbb4f76d2680150001c0028000), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063541291449) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 12355108457
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c03330cfc83ff203ccc30f2303343332300c40030cc0c0300c003c43cf2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 12419108457
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc83cdcf340cdc03730dc334c32
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf303cf0f3f3cf3333ccfc33c0ccc330ccff33
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf033f0cf333f30f3c3fc0fc03cc0f0c3ff0f
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 12547108457
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c330f0033c33330000c33030cf0c33f30
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334cf0d30334cc0d003c403f130034c30d
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c03330033c333233f3430320f0c83f32
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 12611108457
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330ccf030330ccc0333ff00c0303c0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf133cc4cc3130cc400f1cff333cccccf3330cccfc3030cc0f330c031
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb303230f340ccd33334cfcd33c34cc0d30c34cff100fc4c3f130034c0cd
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033f3333033ccc0cf00ccc3f32cfcc83332cf0c80332cccc83333
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 12675108457
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30333c0333033c80ff200fcc00f130334300c000c33030300c43332
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 12739108457
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ccf3333ccf332cf34c320cc8f32
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 14083108457
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff0ccc8c0f1303373332300c4330cccc30300c000c33030cc03000f1
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 15366308457
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c4330cccc30c031c0cc0300c000c3303000cc3300c
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fc0c0e330380cff303343332333c4330dccc373332
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 15382308457
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30380cff33f3433320fcc8c0cd33334330d33cc400f10fc34c3cd
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 15401508457
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf331fc0c43331f00c7f0cc300c4f031fc033f0f00c033f030000c330303c3c0f0cc
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30337c0cd3cc37f00d0cc37f30df0034f3f1fcfc7f0f1003c4f0f10cfc4f00d
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc3e030f83c3e3c0fbf3320c0fbf03e0ccc8f032fc0c8f3cdfc33433cdfcf34f332
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cffffcf83f3e3fcfbf33e0ccf8f33e03cf830ff
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261182) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261182) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 15404708457
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0cd0ccc80c3e300c400f1000c330300c030330d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 15414308457
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc330f0cf3c333f0cccc33f30000c33030cf0c000f0
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f130cc4cf31003c4c0310f03030cc0f330cc31
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd33c343f0d30334c30d0c034cc0d0f034330d
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000f80c3e003fc333233f3430320f0c83f32
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 15417508457
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f80cff33f3433320fcc8c0cd33334330d33cc400f10fc34c3cd
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 16646308457
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c033f00c3c330c0f0000c3c030cc0c3c0f0
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0034f3f1fcfc7f0f1f00c400f13c3c433f1
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330efccc8f00efc0383332f0334f032fc0c8f332
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3fc3cff3f3fff0fffcc3830ff3c3fc0cff
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 16649508457
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff0cc383332ccccb330e303c4c031003c4300c000c33030cc030c0cd
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 16671908457
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc33320cc380c3f300c400f1000c330300c030c0cd
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 16681508457
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033400f13c3c7f0f1fc030c031000c330300c033c031
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccf8f33e0ccc8f332fcccbf33e
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 16684708457
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffff0ff033fcf0fefc0f8333e3c3fc333230337f032300c40030cc0c0300c003c4f0f2
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3300), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 16703908457
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3033433320ccf8c031000c330300c03000f1
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 17987108457
noncomputable def c816tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3030ccc30c0c003300cf0333f0c3c0cf0ccc0030c0c0c303cc0ff0
noncomputable def c816tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc70f1ccc40f133c7031ff30031cf330cc3333ccc3f30331
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c816tll c816tlr
noncomputable def c816trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8c3200cb032f0c83cd03370cd0c37ff1003700dcc373cd
noncomputable def c816trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfffcffc3f3cfc0ffff0ccc3f30c0c3f00ff03c30cc3f
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tll.values = true := by
  decide +kernel
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tlr.values = true := by
  decide +kernel
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trl.values = true := by
  decide +kernel
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trr.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 18051108457
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc03430dc3c73f1003730d
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff32f00ff030ccb332c0c8c32f0c8f32
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0fcf3ff30ffc330fff3f
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 18179108457
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03fccb3323cc8003f0cb3cd30cb0cdcc340cd0f34332
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3f0c3c3cf0ffc3330c0c3c30cf030c0f303fc0fcc3
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffff3f03ff33ff0fc33f3cff0ff
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 18307108457
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7330c300c7300c000c330300c030330c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ff333f033fcf0c3303343332cccc8333f
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 18499108457
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc83cdcf34c32cc340cdc3c73f1c0370cd
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cf03fc0c0c3f00c303000f003300f303
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff33f3cfc0ffc0fcc3f3f0ffc300fc33f
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 18627108457
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f130337c0cdfc030c031000c330300c033c031
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccfcf33ffccc8f0f3fc3cff33f
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 18819108457
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd0f373cdc03730d03c70f1cfc40cd
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3fccbc330ccb3323ccbf33
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3fccfff3fff3f30ffc3f3cfc0ff
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 18947108457
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f033fcc0cd0ccc8f0f30cf30c031000c330300c03000f1
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 19139108457
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f13330fccc0c4ff03030f3000c0c3033c0f0c
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb3cd30cbc3203370cdcfc700dcc343cd
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3fccbc33fccccf3
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0fff0fcf3ffcfccff
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 20483108457
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc80cff03fc4c0cd3333433cc300c403f0000c330300c03000f1
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 21763108457
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc4c031330c430cc0c0303c0c0f33333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f32003fc3c3233f3430320ccc8cccd33c34c0cd3303400f100fc4c00d30c34c3cd
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 23107108457
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc400d03c70f10fc70310cc4fcc0f333cc00c7331
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32c0c8c320cc83cdcf340cd0c3730dc334032
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0c0ffc3fccc30f0c0c3cfc8ff2c30f3c3
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 23171108457
noncomputable def c828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd0c3730d033400d03c70f1cfc700d
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c828tll c828tlr
noncomputable def c828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8f320fcb3f230c8332cf34032c0cb332
noncomputable def c828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c30ccc30f0cfc3
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c828t⟩
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tll.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tlr.values = true := by
  decide +kernel
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trl.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trr.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 23299108457
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83cdcf34c32cc340cdc3c73f1c0370cd
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cff2030f0c333c83f23cc80f2c3cb3f2
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fcf0cfc300ff33f
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 23427108457
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c0f0333c0c0c03333f0cffc3300ccc3c00f30cfcc33c30000c33030cccc33cf0
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4ccf1003c4c33133cc4c0f1300c733cccff3330cc0fc333f0ccf330cc31
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33332cf0c83332cc0c8cfcd0c0c83c3233334cf0d30334cc0d33fc4c00d30c34c3cd
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff033fc00ff303fcccffcffc80ff20ffc833f2cfcc803f2ccfc80fc3
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 23491108457
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4300c300c403310f3c033f0000c330300c3c03ff0
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00fc80cc303f0c33323033403cd03f340f32
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
