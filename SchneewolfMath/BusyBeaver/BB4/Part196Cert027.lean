import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1998M : Machine 4 := unpackMachine4 5832775217
noncomputable def c1998tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5f2dac872a0dab6b220a836adac8775cdab6b2000036adac801dcdab6b221d736adac872a001df2a1dd70077ca8875c01df2a20a4800018000000000601ca4800018001dc01df2a20a80077ca8
noncomputable def c1998tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e5b5db9ebbb56d76e550ed5b5db9000f56d76e7ae50003ba55414000ee94eeed5b5db9000196d4a040000003281000156d4a05ca85f2dac8775d7cb6b221d75f2dac882a17cb6b20ee50003ba5
noncomputable def c1998tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32043621064) c1998tlll c1998tllr
noncomputable def c1998tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15050ef9dc13b943be7707ae50ef9dc1eb9596d770550555b5dc13b9596d770550565b5dc13b9556d7707aee8ef9db9543a3be76e40038ef9db9ebbb96d76e550ee5b5db93bba3be76e7ae555b5dc1
noncomputable def c1998tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xda94e0800036bb91e54243be5bb4ee90ef96edeba43be5bb40000065382542596d5bb4ee965b56edeba596d5bb550955b56ed3ba556d5bb7ae955b56ed002596d5bb40090ef96ed
noncomputable def c1998tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505791213) c1998tlrl c1998tlrr
noncomputable def c1998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1026201181625) c1998tll c1998tlr
noncomputable def c1998trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a836bb976875cdaee5d9ca836bb97601dcdaee5d9ca85f3beaa82a17cefaa9dd736bb976775d7cefaaa0a836bbeaa01dd7cefaaa1d736bbeaa01dcdaefaa9dd736bbeaa72a0daefaaa1d75f3beaa
noncomputable def c1998trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x150555b58373b9556d60dfae555b5837000f56d5c5e0a8000050f000e000dc5c003e5b571701dc000143cee500004835414000120dca85f3b976775d7cee5da1d75f3b97682a17cee5d9ca8000050f
noncomputable def c1998trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32043678070) c1998trll c1998trlr
noncomputable def c1998trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a85f2d557875d7cb555dca85f2d55701dd7cb555dca836ad55782a0dab555ddd75f2d557775cdab555d5050ef983701dcdab555cee50ef9837eb9596d60dd50565b5837eb943be60de1d736ad557
noncomputable def c1998trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xebba3be5dbd50e8ef976f543b96d5dbceeee5b576febbb96d5dbceee8ef976febbb56d5dbe0a800775673bbb56d5dbe1d700775675414000e17ddd7007756772a001dd59d50ed5b576f
noncomputable def c1998trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047201384543) c1998trrl c1998trrr
noncomputable def c1998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023651043383) c1998trl c1998trr
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99858718) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1df201df2dad5b5be5adab40018000), (unpackWindows 13 3 5 0x2a1debba77760a83950875ceeb80772a0aeb9477280038000), c1998t⟩
theorem c1998tlll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlll.values = true := by
  decide +kernel
theorem c1998tllr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tllr.values = true := by
  decide +kernel
theorem c1998tll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32043621064) c1998tlll c1998tllr (by decide +kernel) c1998tlll_closed c1998tllr_closed
theorem c1998tlrl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlrl.values = true := by
  decide +kernel
theorem c1998tlrr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlrr.values = true := by
  decide +kernel
theorem c1998tlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505791213) c1998tlrl c1998tlrr (by decide +kernel) c1998tlrl_closed c1998tlrr_closed
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1026201181625) c1998tll c1998tlr (by decide +kernel) c1998tll_closed c1998tlr_closed
theorem c1998trll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trll.values = true := by
  decide +kernel
theorem c1998trlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trlr.values = true := by
  decide +kernel
theorem c1998trl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32043678070) c1998trll c1998trlr (by decide +kernel) c1998trll_closed c1998trlr_closed
theorem c1998trrl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trrl.values = true := by
  decide +kernel
theorem c1998trrr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trrr.values = true := by
  decide +kernel
theorem c1998trr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047201384543) c1998trrl c1998trrr (by decide +kernel) c1998trrl_closed c1998trrr_closed
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023651043383) c1998trl c1998trr (by decide +kernel) c1998trl_closed c1998trr_closed
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99858718) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5839175217
noncomputable def c1999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc73ff13ffc7cff1c3fc4cff10ffc700f1f0fc000f1c0fc000300c0c003f030fc00ff1
noncomputable def c1999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fcefffc80fcecffcbcff20ffc8fff2c3fcbc3f203fcb03f2c03f403f230fc8cff2
noncomputable def c1999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1999tll c1999tlr
noncomputable def c1999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc0cf0c33f00cf3003c00cf3033c000f000cf00333ff3bcfce0ff3b3fcefff3b000f
noncomputable def c1999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3f0fcf33f3c3fcffcf3f33cf3cf3fc3cfc0f3cc3cf0cf3c0fcf
noncomputable def c1999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c1999trl c1999trr
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1999t⟩
theorem c1999tll_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tll.values = true := by
  decide +kernel
theorem c1999tlr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tlr.values = true := by
  decide +kernel
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1999tll c1999tlr (by decide +kernel) c1999tll_closed c1999tlr_closed
theorem c1999trl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trl.values = true := by
  decide +kernel
theorem c1999trr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trr.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c1999trl c1999trr (by decide +kernel) c1999trl_closed c1999trr_closed
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 5855175217
noncomputable def c2000tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x328100000ccea32815314e00075ba8db14e00075ba8000091d6f99c000000be675180000ec00075ba800000000001803b1490000018053949000001803b14e00075ba8
noncomputable def c2000tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xec1d6f9daa5394c1d6f9daa0000000065382000009d465382000001d6f981e01d8a00eb7cb97298a00eb7cb9629ca00003aa500000adf33aa50000700eb7cb166d8a00eb7cb9
noncomputable def c2000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32478542707365) c2000tll c2000tlr
noncomputable def c2000trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x70000361700007ccea36175314e0000050fdb14e0000050f000ecbe67550f629ca0000048300000adf304835336c1d6f9daadb36c1d6f9daa01d8a00000483000ec0000050f
noncomputable def c2000trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7299b00eb766766d9b00eb7667db36c0007555f629ca00eb766701d9b00eb76675394c0007555f3b36c0007555f7298a0000375766d8a0000375701d8aadf337575336c0007555f
noncomputable def c2000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039373989549391) c2000trl c2000trr
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041701861825962) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x1d6f900eb7be67500075adf33ccea30000300000), (unpackWindows 17 4 5 0x66d9b7299b01d9bdb14e5314e3b14edb36c5336c3b36c5394c000ec629ca66d8a7298a01d8a0000700000), c2000t⟩
theorem c2000tll_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tll.values = true := by
  decide +kernel
theorem c2000tlr_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tlr.values = true := by
  decide +kernel
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32478542707365) c2000tll c2000tlr (by decide +kernel) c2000tll_closed c2000tlr_closed
theorem c2000trl_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000trl.values = true := by
  decide +kernel
theorem c2000trr_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000trr.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039373989549391) c2000trl c2000trr (by decide +kernel) c2000trl_closed c2000trr_closed
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041701861825962) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 5871175217
noncomputable def c2001tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc73ff13ffc7cff1c3fc4cff10ffc700f1f0fc000f1c0fc000300c0c003f030fc00ff1
noncomputable def c2001tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ffefffc80ffecffcbcff20ffc8fff2c3fcbc3f203fcb03f2c03f403f230fc8cff2
noncomputable def c2001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2001tll c2001tlr
noncomputable def c2001trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc0cf0c33f00cf3003c00cf3033c000f000cf00333fffbcffe0fffb3ffeffffb000f
noncomputable def c2001trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3f0fcf33f3c3fcffcf3f33cf3cf3fc3cfc0f3cc3cf0cf3c0fcf
noncomputable def c2001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c2001trl c2001trr
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2001t⟩
theorem c2001tll_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tll.values = true := by
  decide +kernel
theorem c2001tlr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tlr.values = true := by
  decide +kernel
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2001tll c2001tlr (by decide +kernel) c2001tll_closed c2001tlr_closed
theorem c2001trl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001trl.values = true := by
  decide +kernel
theorem c2001trr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001trr.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c2001trl c2001trr (by decide +kernel) c2001trl_closed c2001trr_closed
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 5877575217
noncomputable def c2002tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbe6232819314e00075ba8db14e00075ba8000000000328100000adf3118000000000001803b149000001805394900000180000ec00075ba8
noncomputable def c2002tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x62a4c1d6f9daa00000cc465382000001d6f989e66d8a00eb7cb9629ca00003aa50000700eb7cb15498a00eb7cb90000000065382
noncomputable def c2002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32478542707365) c2002tll c2002tlr
noncomputable def c2002trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7be623617db14e0000050f000ecadf3150f0000700003617000ec0000050fdb36c1d6f9daa01d8a00000483629ca000004839314e0000050f
noncomputable def c2002trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x66d9b00eb76673b15200eb76675499b00eb76679336c0007555f5498a0000375766d8a0000375762a4c0007555fdb36c0007555f
noncomputable def c2002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32479036545351) c2002trl c2002trr
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2589814233734570) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x1d6f900eb700075adf31be6230000300000), (unpackWindows 15 4 5 0x66d9b5499b3b152db14e9314edb36c9336c62a4c000ec629ca66d8a5498a01d8a0000700000), c2002t⟩
theorem c2002tll_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tll.values = true := by
  decide +kernel
theorem c2002tlr_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tlr.values = true := by
  decide +kernel
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32478542707365) c2002tll c2002tlr (by decide +kernel) c2002tll_closed c2002tlr_closed
theorem c2002trl_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002trl.values = true := by
  decide +kernel
theorem c2002trr_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002trr.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32479036545351) c2002trl c2002trr (by decide +kernel) c2002trl_closed c2002trr_closed
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2589814233734570) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 5880775217
noncomputable def c2003tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5f312813b14000ea958a70075ba80000000ca04000473128101d801d6ea19260075ba8000000006018a48000180729200006019b60075ba8
noncomputable def c2003tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3df31cb13b257cc72c4ecdc731cb193371cc72c76cdc731cb13b251cc72c64c94731cb1db14000ea954e50003aa5000f1cc72c76c94731cb1
noncomputable def c2003tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526782962341) c2003tlll c2003tllr
noncomputable def c2003tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24cd8eb7cb1db363adf2c64c90eb7cb1db243adf2c4ecd8eb7cb1db377cc72c40038eb7cb1db257cc72c4ecddf31cb193377cc72c4ec90eb7cb1
noncomputable def c2003tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d998e772807656f9daa64995be76a99b656f9daa00019894e08000663989e93143adf2e76c50eb7cb900000194e0800056f989e
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014969892025) c2003tlrl c2003tlrr
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527956507825) c2003tll c2003tlr
noncomputable def c2003trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19b656f98ee3b14000120d9b666398ee01d95be63b992656f98ee66d95be772807666398ee66d998e772807656f9dca64995be772992666398ee
noncomputable def c2003trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64995be651d926663994766d998e651c07656f9947000f1cc585c003df3161701d8000143d8a7000050f000e000d85c0766639947
noncomputable def c2003trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861255299) c2003trll c2003trlr
noncomputable def c2003trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36cdc7316673b257cc599f6c947316673b371cc599e4cdc73166766d801d557cec947316679314000dd5f6c50003757649801d557e4c94731667
noncomputable def c2003trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdb363add99f6c90eb76673b363add99e4cd8eb7667db377cc599cec90eb7667db257cc599cecddf3166793377cc599e4c90eb7667
noncomputable def c2003trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527956506215) c2003trrl c2003trrr
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1766933371207) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728294657482) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xadf398e475b8075be631cc40018000), (unpackWindows 16 3 5 0xdb37266cecded92932476498a7336c649803b14e56d8a931476280038000), c2003t⟩
theorem c2003tlll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlll.values = true := by
  decide +kernel
theorem c2003tllr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tllr.values = true := by
  decide +kernel
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526782962341) c2003tlll c2003tllr (by decide +kernel) c2003tlll_closed c2003tllr_closed
theorem c2003tlrl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlrl.values = true := by
  decide +kernel
theorem c2003tlrr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlrr.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014969892025) c2003tlrl c2003tlrr (by decide +kernel) c2003tlrl_closed c2003tlrr_closed
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527956507825) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trll.values = true := by
  decide +kernel
theorem c2003trlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trlr.values = true := by
  decide +kernel
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861255299) c2003trll c2003trlr (by decide +kernel) c2003trll_closed c2003trlr_closed
theorem c2003trrl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trrl.values = true := by
  decide +kernel
theorem c2003trrr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trrr.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527956506215) c2003trrl c2003trrr (by decide +kernel) c2003trrl_closed c2003trrr_closed
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1766933371207) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728294657482) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 5883975217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc73ff13ffc7cff1c3fc4cff10ffc700f1f0fc000f1c0fc000300c0c003f030fc00ff1
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ffefffc80ffecffcbcff20ffc8fff2c3fcbc3f203fcb03f2c03f403f230fc8cff2
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc0cf0c33f00cf3003c00cf3033c000f000cf00333fffbcffe0fffb3ffeffffb000f
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3f0fcf33f3c3fcffcf3f33cf3cf3fc3cfc0f3cc3cf0cf3c0fcf
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 5826383217
noncomputable def c2005tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc703f130fc700f1000c03030003c403f1
noncomputable def c2005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c3f2c03f403f2c0fcbc3f2
noncomputable def c2005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2005tll c2005tlr
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cff033c30cf0cf3cc00fc00cf000ffffc83ff2cffc8fff2000ccc0cf
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2005t⟩
theorem c2005tll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tll.values = true := by
  decide +kernel
theorem c2005tlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlr.values = true := by
  decide +kernel
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2005tll c2005tlr (by decide +kernel) c2005tll_closed c2005tlr_closed
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 5826391217
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00ccff2ffcb00f0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 5826399237
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f103f70fd3333ccc00c0c30c0300f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33fcbff200ccff3
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 5826399337
noncomputable def c2008tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20a7db6d6c8829f2b6db220a7b5ad6c8829e01b5b220a78dad6c8829fb6b5b200038e56dc0000ed95b7000006e56180000000006020a4800018000016dcac920a780036c8
noncomputable def c2008tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040004ac328101e036cadd007835b2b7401e1b6cadd0f0eedad9643c3b6db6590f0e8dad9643c3a000e590f0e806d9643c3ad6b65900780072b74
noncomputable def c2008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1286453588) c2008tll c2008tlr
noncomputable def c2008trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e0000143c0780e5650f00016194e08f05000048300016dd520cf056dadcbd3c156db72f4f050dadcbd3c14000f294f05006dcbd3c14d6b72f40000065382
noncomputable def c2008trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c15b6c9f6cf055b727db3c1401c9f6cf050db27db3c14d6c9f6c0780db9eab01e0d6e7aac003cac381701e1b95943c003800381701e001e7aac0786db9eab
noncomputable def c2008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32269231375) c2008trl c2008trr
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78494365) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4adbdcacd95872b5b72db64d6c86d90072b6dbb6b5ad68dad00db2b0c0018000), (unpackWindows 4 3 5 0x1e078280038000), c2008t⟩
theorem c2008tll_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tll.values = true := by
  decide +kernel
theorem c2008tlr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tlr.values = true := by
  decide +kernel
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1286453588) c2008tll c2008tlr (by decide +kernel) c2008tll_closed c2008tlr_closed
theorem c2008trl_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008trl.values = true := by
  decide +kernel
theorem c2008trr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008trr.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32269231375) c2008trl c2008trr (by decide +kernel) c2008trl_closed c2008trr_closed
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78494365) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 5826399457
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33fcbff200ccff3
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 5826399537
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6298c00071afc7298c00071afc5319f000038dc0000700e35cb8000091c6b98cc01ddf000038dc3b94c00e35cb0000008d731aa46314c00e35cb03b949000001800000000000180631490000018000000ae635180eb94c00e35cb0
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7298c8d73beaa000ee8d73beaa000008d465382775ca1c6b9db100000000653826298c8d73beaa01dca1c6b9db101dca00003ba55318a1c6b9db1000001c6b999d000000000328100000cc6a32815318a00003ba5675ca1c6b9db1
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022202682108) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7298c00077fab000ee00077fab00007cc6a3717000eeae63550f00007000037176298c00077fab7298c0000050f000008d7334836298c0000050f5318a000004833bbae8d73beaaebbae8d73beaa01dca00000483000ee0000050f
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x675dd1c6b976f775dd1c6b976f5319d1c6b976f3bbae00e35567ebbae00e3556701ddd1c6b976f7298c00e35567775ca0007165701dca8d7316575318a00071657eb94c000036473b94c1c6b9647675ca00071657633ae00e35567
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1743052347553351) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1745674650762922) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x1c6b9ae63500e358d73100071cc6a30000300000), (unpackWindows 19 4 5 0x775dd675dd01ddd5319debbae3bbae633ae000ee7298c6298ceb94c3b94c6314c775ca675ca01dca5318a0000700000), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022202682108) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1743052347553351) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1745674650762922) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 5893447237
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c000c03c4ff2
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 5893447257
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f230c40f100c000c00c70f1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033ffc80cec33b033
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 5893447277
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f100c83f230c7c3100c000cc0300f1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf333bcceffc80cec338033
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 5893447297
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c000c03c4ff2
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 5893447337
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f2f03c403f2c0fc800f1c03c4000c000c300300c0c4c0f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33f00cec00cff3f2ccfc8f3f200338c00f
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 5893447357
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233c8c3103c403100c000cc0c70f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc3380333fcbff2033b033
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 5893447377
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f200cb03230cbc3103c700c00c000c30c70f1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33c03cccef3380ce3fcbff2c338033
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 5893447397
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033033b0cec0ccff20fcb3f203c40300030c31c3c7ff2
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 5893447457
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c003c03c4ff2
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 5893447477
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f130c83f230c7c3100c003cc0f00f1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf333bcceffc80cec338033
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 5893447497
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c003cc0f00f1
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cf00f333fcce033b0ce3338033
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 5893447537
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1003c700f100fc4003c000c000f0c03c03031
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c3f2f0fc403f2c0fcbc3f2
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fc03380033c00cffff20ffcb3ff23ffc800ce
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 5893447557
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c003c03c4ff2
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 5893447577
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc80f100c003c30c70f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033ffc80cec33b033
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 5896655217
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfc800d0fc80f100c0c31c3c4ff2
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 5896695217
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f20003403f2c0fcb00f1303c43031000c30030003c7c0f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33f00cec00cff3f2ccfc8f3f200338c00f
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 5896775217
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1c03c403f1c0fc43031000c000f0c03c000f1
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c3f2000f403f2c0fcbc3f2
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fc03380033c00cffff20ffcb3ff23ffc800ce
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 5899847217
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0c31f0c4032
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf333bccec0380cec338033
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 5903047217
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00cc0cec33800f3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
