import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1691M : Machine 4 := unpackMachine4 718621337
noncomputable def c1691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc33c0c0c3300cffc000c3033cf0fcc0cf0f0c0030c0c0c303cc0ff0
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c4f310cc7331fcc4c3100c70313f33f0c3333cccff33c31
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1691tll c1691tlr
noncomputable def c1691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f37ccdc334ccd0f37f0dcc34f0df03400dc034c0d0c340cd
noncomputable def c1691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f3fc3bc0e3c3b033ffcbcf23fcbf32f0c8f3233c8c0e
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1691t⟩
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tll.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tlr.values = true := by
  decide +kernel
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691trl.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691trr.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 718621457
noncomputable def c1692tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a8ed39d8016b075a70005ace739d8016b69ce760b9a800058c0000000060165380001802b12000060005a80769c0
noncomputable def c1692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x169da0573558076815000139da0540004ed0281cd560000a04000000328100016840a040003ad0815
noncomputable def c1692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24355092952) c1692tll c1692tlr
noncomputable def c1692trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaeb4ed54002da73b55000a3b4ed5405cda0eb550158000f494b9a8ed072d000a01eb2c4002ce73b55
noncomputable def c1692trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x158000120c002da76ac20172000eba8002bad0ac2aaca0000e08002800060e000a3b42b08002ce76ac2
noncomputable def c1692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740124773) c1692trl c1692trr
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934133766941) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a769ced075803b3ad31da769ce739bad01da168380018000), (unpackWindows 7 3 5 0x2e4b9a80accd5755940028000), c1692t⟩
theorem c1692tll_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tll.values = true := by
  decide +kernel
theorem c1692tlr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tlr.values = true := by
  decide +kernel
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24355092952) c1692tll c1692tlr (by decide +kernel) c1692tll_closed c1692tlr_closed
theorem c1692trl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692trl.values = true := by
  decide +kernel
theorem c1692trr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692trr.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740124773) c1692trl c1692trr (by decide +kernel) c1692trl_closed c1692trr_closed
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934133766941) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 718621477
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33558003b1d000139da0540005a7681500013b40a04000000328100016840a040003ad0815016b69ce76005ad9d69c0016b39ce760ac4800018000000000602ab380001802e6a000163005abad39d8
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x172000eba80560000483000b39dab08002800060e000aeb42b08002da76ac2000b675a194002da73b55000aeb4ed5405c8eceb552e6a01d9cb4002807acb1000b39ced573558000382
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464869) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b59d600eceb4ed39ce7375a03b380018000), (unpackWindows 6 3 5 0x5c973501599aac0028000), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464869) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 718621497
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f348003c1d000118d1c54000523471500011a38a04000000328100014738a04000328e715016748c6340059e1948b8016718c6340aa380001800000000060269380001802de60001230059b2918d0
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbcd20000e0c0550000383000b48d26e8002b28e9ba000b18d26e805b80039e2000b8651d74002d231a4d000aca4693405b8f0ca4d2de601e18940028078ba9000b18c6934002800050e
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817029149) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e291a4634c328ca46918c631651c3c300018000), (unpackWindows 6 3 5 0x5b96f3015579a40028000), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817029149) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 718781217
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c403100c0c30c0c4331
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cfc3233cbcf203370cdc034c0df034c32
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 718941217
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0e33c80cdc337cf203c4f31fcc433100c0c30ccc70f1
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 1999101217
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c303030c3331
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0ec0cccf2f3c40cdc337cf2
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 3279101217
noncomputable def c1698tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ceba8ea360b3a8e3a8d82ceae8ea360b3ac63a8d82ceaeb3a360b3aeace8d800000000600a7480001802a920000600b3a807a8d8
noncomputable def c1698tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ceb18c63a3b3a8e318e82ceae8c63a3b3aba318e82ceb67463a3b3ad9d18e8ecea000e3a0b3a80718e8ecea01c63a0b3a8e318e8
noncomputable def c1698tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771617732840) c1698tlll c1698tllr
noncomputable def c1698tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ab38a0733600002810000000ca0400059ce281ecea3d463a0b3ac7518e82ceba8c63a3b3aea318e82cea3d463a3b3ac7518e8
noncomputable def c1698tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xccfa38ead34b99eaceeb10173ab3ad340028e3ab4d614e000f4940550003d25ccd83d59c5400047567159b0a01eac74002807aca9
noncomputable def c1698tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61662997) c1698tlrl c1698tlrr
noncomputable def c1698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070226204904) c1698tll c1698tlr
noncomputable def c1698trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9f66e8c75540598e31d559f6638c7554059ba31d55016601c75567d98071d55000b18ead3733ec63ab4d000ba8ead34059d9d1d55
noncomputable def c1698trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaeb3a6e8b99c7567759b0a0000e08002800050e01663d47554059c751d559f6718c7554059ea31d559f67a8c7554002d9d6765
noncomputable def c1698trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098577749) c1698trll c1698trlr
noncomputable def c1698trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1663d5aaec05500004832e66000183c059d9d6abbccfb1d5a6e805c80039ea000a3d5a6eb33e8f569ba000b1d5a6e98538000483
noncomputable def c1698trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9f67a8eab6c059c63aadb9f6718eab6c059ea3aadb9f6638eab6c059ba3aadb016601eab6e7d9807aadb016638eab6e7d9ba3aadb
noncomputable def c1698trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24099777211) c1698trrl c1698trrr
noncomputable def c1698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783083962) c1698trl c1698trr
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732146509) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xd47518e9d1d0e3a00f51d587ab59d68ea23d47518c631746238c6ce88071d59ceb380018000), (unpackWindows 11 3 5 0x199f405ccfb32e6602cf33600aa614f36140028000), c1698t⟩
theorem c1698tlll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlll.values = true := by
  decide +kernel
theorem c1698tllr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tllr.values = true := by
  decide +kernel
theorem c1698tll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771617732840) c1698tlll c1698tllr (by decide +kernel) c1698tlll_closed c1698tllr_closed
theorem c1698tlrl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlrl.values = true := by
  decide +kernel
theorem c1698tlrr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlrr.values = true := by
  decide +kernel
theorem c1698tlr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61662997) c1698tlrl c1698tlrr (by decide +kernel) c1698tlrl_closed c1698tlrr_closed
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070226204904) c1698tll c1698tlr (by decide +kernel) c1698tll_closed c1698tlr_closed
theorem c1698trll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trll.values = true := by
  decide +kernel
theorem c1698trlr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trlr.values = true := by
  decide +kernel
theorem c1698trl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098577749) c1698trll c1698trlr (by decide +kernel) c1698trll_closed c1698trlr_closed
theorem c1698trrl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trrl.values = true := by
  decide +kernel
theorem c1698trrr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trrr.values = true := by
  decide +kernel
theorem c1698trr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24099777211) c1698trrl c1698trrr (by decide +kernel) c1698trrl_closed c1698trrr_closed
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783083962) c1698trl c1698trr (by decide +kernel) c1698trl_closed c1698trr_closed
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732146509) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 5839101217
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f303b03333c80cdc337cf203c4f31fcc433100c0c30ccc70f1
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 9679101217
noncomputable def c1700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ff3c333f0fc3c3ff30cc3c33cf0fccc3fc30cccc3f030000c33030cf0c33f30
noncomputable def c1700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0d3cc343f0d3f0340c0d0f034330d0c03400f1000343331fffc000310fcc4f00d
noncomputable def c1700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1700tll c1700tlr
noncomputable def c1700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e3ffc8300e3f3c83c323c3c8f3f23ff34f3cd33f34fccd3c334cccd30f343032
noncomputable def c1700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfff33ff3cfffc3ffc0ffcc3ff0cf3fcccf33333cccfc333c0cccc3330ccff00f
noncomputable def c1700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1700trl c1700trr
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1700t⟩
theorem c1700tll_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tll.values = true := by
  decide +kernel
theorem c1700tlr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tlr.values = true := by
  decide +kernel
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1700tll c1700tlr (by decide +kernel) c1700tll_closed c1700tlr_closed
theorem c1700trl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trl.values = true := by
  decide +kernel
theorem c1700trr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trr.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1700trl c1700trr (by decide +kernel) c1700trl_closed c1700trr_closed
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 10959101217
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc0ec0cfcf2c334cf2303b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 12239101217
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400f1003340331000c03030cc0c03331
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c300f3c03cc0333c3c8300e000cc000f
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 14799101217
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb788003d2d0150000f0740028078ba10001aa31854000518c28100018a30a040003f146152c663d3df80b19bdef7e02c67a7bdf82f15800018000000000600a8380001802c6601e9f400000003281
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58e9f89d301623d526cc058bdf89d301500000e0c002bf148b2016e000e388b78800058f000a00010380588f4fc4d000a3d51974058bdefc4d000ba7e291405b807aa450163a7bf134002ea8c8b2
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736070213) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1eb4fc3df81ea8fc507a7e9ef7bdfaa300018000), (unpackWindows 6 3 5 0x5b96f1016202a00028000), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736070213) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 16079101217
noncomputable def c1704tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3af2318e82ceb18c63a0b3aea318e82cea01c63a0b3ad9dc8d82cea000e3a0b3a8e318e82ceba8ea360b3a8e3a8d82ceb18ea360aa4800018000000000600a7480001802cea01ea360b3af23a8d8
noncomputable def c1704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28e3ab4d000a01eb2a4b99eacee35694e000f49400047567159b4a01eac740550003d250001cb39c5400059ce2810001ab38a0733680002812ceb1d463a0b3abb918e80000000ca073368f56715
noncomputable def c1704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771633780968) c1704tll c1704tlr
noncomputable def c1704trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eace9ba9b4a0000e08002800050e0166ee475540598f51d5501671d47554002bb967650167a8c75540598e31d55016718c755405cd9dcb4d000ba8ead34002f23ab4d016601c7554059f231d55
noncomputable def c1704trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x167a8eab6c059f23aadb016638eab6c059bb96abb016601eab6c059c63aadb01663d5aaec05500004832e660001a3c05c80039ea000a3d5a6e8002c7569ba694e000120c059c756abb
noncomputable def c1704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791472570) c1704trl c1704trr
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744729421) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x59dce475a8ea31d0e3a00f4ee5a3ab0f5677231d447a8f231d46318c47188071e59dab380018000), (unpackWindows 9 3 5 0xb92e6602cf33680aa694f36940028000), c1704t⟩
theorem c1704tll_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tll.values = true := by
  decide +kernel
theorem c1704tlr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tlr.values = true := by
  decide +kernel
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771633780968) c1704tll c1704tlr (by decide +kernel) c1704tll_closed c1704tlr_closed
theorem c1704trl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704trl.values = true := by
  decide +kernel
theorem c1704trr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704trr.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791472570) c1704trl c1704trr (by decide +kernel) c1704trl_closed c1704trr_closed
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744729421) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 17359101217
noncomputable def c1705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3adb918e80000000ca04b3a8e318e82ceb18c63a0b3af2318e82cebab72360b3a80038e800000000601a7480001802a920000600b3a80718e8
noncomputable def c1705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb18ead34002807aca92e663d5b8d40028e3ab4dccda01eac766d38003d250001ab38a0400072ce71500011d59c540550003d25
noncomputable def c1705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94167681) c1705tll c1705tlr
noncomputable def c1705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbcb3a6e8002db96765ccda0000e08002800050e016718c7554059f231d550173ab72d340598071d55016638c7554059db91d55
noncomputable def c1705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x167c8eab6c059807aadb016638eab6c059c63aadb0154000120cb99800068f000b1d5a6e805c80039ea9b4e000120c059db96abb
noncomputable def c1705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687172026) c1705trl c1705trr
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 790866765) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xd5b9c8ea31d0e3a00f56e5a3ab0f56b723c8c63188e3100e3cb380018000), (unpackWindows 8 3 5 0x1725ccc059e66d0155369c0028000), c1705t⟩
theorem c1705tll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tll.values = true := by
  decide +kernel
theorem c1705tlr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlr.values = true := by
  decide +kernel
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94167681) c1705tll c1705tlr (by decide +kernel) c1705tll_closed c1705tlr_closed
theorem c1705trl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trl.values = true := by
  decide +kernel
theorem c1705trr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trr.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687172026) c1705trl c1705trr (by decide +kernel) c1705trl_closed c1705trr_closed
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 790866765) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18639101217
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2de201e34b6f158003c1d000a01e2e840003f1461500018a30a040006a8c6150150000f07400000032812c67a7bdf80b19e34f7e02c663c69f4000000001802a0e00006022b380001802c66f7bdf80000518c281
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x163a7e274c058e3549b30162f7e274ef158000383016e000e38805400003832de2000163c002ea8c8b2000b8d51974002800040e0163a7bf134002e9f8a45016e3c6a914058bdefc4d01638d3f134002bf148b2
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736070213) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1e35a7e1efc0078c6a8fc531a7e9ef7bdfaa300018000), (unpackWindows 7 3 5 0x2dcb7880b1bc5602a00028000), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736070213) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 22479101217
noncomputable def c1707tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c333f0fc3c3ff30cc3c33cf0fccc3fc30cccc3f030000c33030cf0c33f30
noncomputable def c1707tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd3f334c0cd0cc343f0d3c3343f31003c40031cffc3fff00ccc40c0d
noncomputable def c1707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1707tll c1707tlr
noncomputable def c1707trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0333c0cc300e3cfc8fff20f0383c323c3c8ffcd3cf34cfcd0c0c8fcf2
noncomputable def c1707trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff0fffccffff3fff3fcff33fc0fcf3333f0ccc33333ccffc3f
noncomputable def c1707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1707trl c1707trr
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1707t⟩
theorem c1707tll_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tll.values = true := by
  decide +kernel
theorem c1707tlr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tlr.values = true := by
  decide +kernel
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1707tll c1707tlr (by decide +kernel) c1707tll_closed c1707tlr_closed
theorem c1707trl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trl.values = true := by
  decide +kernel
theorem c1707trr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trr.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1707trl c1707trr (by decide +kernel) c1707trl_closed c1707trr_closed
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 23759101217
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfcc40f1c3c733100c0c300cc4f31
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff033c0fccce33cbcf2303bcce
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 719421237
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310f333cc3f300cc00c0c3000330cc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf230380cd3cc40f1c3c70cd
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 719421337
noncomputable def c1710tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c1710tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc30c0c3fc000cc033c0c
noncomputable def c1710tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3312) c1710tlll c1710tllr
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc73313cc7c31c0c4c310cc7fcccf30fccf3300ccc330ccc0f30031
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf3340cd3c37f0dc33430d3037c0d00370f133c7cf1c03730d
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cff0ef038f0ec0cfff2f3c8ff2fcc8c32f0c8f3233c8c0e
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1710t⟩
theorem c1710tlll_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tlll.values = true := by
  decide +kernel
theorem c1710tllr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tllr.values = true := by
  decide +kernel
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3312) c1710tlll c1710tllr (by decide +kernel) c1710tlll_closed c1710tllr_closed
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 3279741217
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03c70f10034331ccc403100c0c30c0c4f31
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3f3b033003f0ce0f38c0e33cbcf2033b3ce
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 4559741217
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0f103370cdccc4f3100c0c300cc40f1
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cf033033f3ce0038c0e0f38fce
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 5839741217
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0f103370cdccc4f3100c0c300cc40f1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033cfce30383cecf38033
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 16079741217
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd30340cd00340f1c3c700dccc4c310cc403100c0c30c0c4f31
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc0cf3ce3f3803f33380cec33bcf2f0c8cf230383ce
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 17359741217
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033733100c0c300cc4f31
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303ff3cef3c8c0e0f38fce
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 21199741217
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34f0f2003c40ff1303343ff00ccc433f0000c3303003fc00f31
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff03f383fce0ffc8300e0cf38c033
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 22479741217
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3fc7ff10fc4cf1f3c73f103c4f31fcc433100c0c30ccc70f1
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccfceff3b03f0f38ccef338c0e33cbcf2f03b3ce
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 5839901217
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0f103370cdccc4f3100c0c300cc40f1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33c3cfcf3c00f3038033c0cc0cf
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 17359901217
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf2c3c40cdc334f31fcc433100c0c30ccc40f1
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ffc0cf03f3038ccef3380ff
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 18639901217
noncomputable def c1720tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f7a8f518e87deb1d463a1f7ac6318e87deba8c63a1f7af2318e87dea000e3a1f7a80718e800000000600a838000180bace0000601f7a8e318e8
noncomputable def c1720tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f7af39c8f00000000ca05f7a8f5c8f07deb1d723c1f7aeb9c8f07deb18ea3c1f7aea3a8f07debce463a1f7a807a8f07dea38ea3c1f7af23a8f0
noncomputable def c1720tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163299916008) c1720tlll c1720tllr
noncomputable def c1720tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x475ce3d000b1d738f4002807aca103ee01eb8b4afb807ae2d0001ce718540540003d1d0001ae70a04000739c2810001ae71855f758003d1d
noncomputable def c1720tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3efc8c7554afbc631d5503efa8c7554afbea31d5503ee38c7554afb8e31d55000bae738f40fb8071d552bee01c75540fbc631d55
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112840253) c1720tlrl c1720tlrr
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 121160321) c1720tll c1720tlr
noncomputable def c1720trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x578e3ae5d001f18eb9740fbf391d552befce475540078e3ae5d2bef1d475540fbeb91d5503ee3d47554afb8f51d5503ef1d47554afbeb91d55
noncomputable def c1720trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c80039ea000a3d727c8002800040e000bae726c8002f39c9b2015fc8eb9740078f5ce5d001fa8eb974057ea3ae5d001fc8eb9740578f5ce5d
noncomputable def c1720trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23561743965) c1720trll c1720trlr
noncomputable def c1720trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c75cbcf001fae72f3c0007393797015e000ef3c0078f5cbcf7dd60000e0cafb800058f000bae727c8002f39c9f201500000e0c0006b93797
noncomputable def c1720trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3efce72bcc0fb8f5caf303ef1d72bcc0fbeb9caf303ef18eabcc0fbea3aaf3000a01cdf9c0fb807aaf303ee38eabcc0fbf23aaf3
noncomputable def c1720trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134494159) c1720trrl c1720trrr
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745916914) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754826026325) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xe739ae723ae0f5ce475a8ea31d0e3a00f5ce475c8c7511ea3c8c7518c6311c6201c40018000), (unpackWindows 8 3 5 0x2bee07dc057800f7dd602a00028000), c1720t⟩
theorem c1720tlll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlll.values = true := by
  decide +kernel
theorem c1720tllr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tllr.values = true := by
  decide +kernel
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163299916008) c1720tlll c1720tllr (by decide +kernel) c1720tlll_closed c1720tllr_closed
theorem c1720tlrl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlrl.values = true := by
  decide +kernel
theorem c1720tlrr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlrr.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112840253) c1720tlrl c1720tlrr (by decide +kernel) c1720tlrl_closed c1720tlrr_closed
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 121160321) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trll.values = true := by
  decide +kernel
theorem c1720trlr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trlr.values = true := by
  decide +kernel
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23561743965) c1720trll c1720trlr (by decide +kernel) c1720trll_closed c1720trlr_closed
theorem c1720trrl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trrl.values = true := by
  decide +kernel
theorem c1720trrr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trrr.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134494159) c1720trrl c1720trrr (by decide +kernel) c1720trrl_closed c1720trrr_closed
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745916914) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754826026325) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 1997029217
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333c0bf02c334302cc08c0e
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 3277029217
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7cf1c3c4cf10fc70f000c4c3000c303003c00f1
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03ccce303bc0ef33b3023c08c0203370cd0c0bf02
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 4557029217
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103343f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333c0bf020008302cc08c0e
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 5837029217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103343f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cf033fc08c0e0c0b3023c08cce
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 9677029217
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1f0c70f030c4c3000c303003c00f1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03ccce303bc0ef33b3023c0bc0203370cd0c0bf02
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 10957029217
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc70f003c4c3000c303003c30f1
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03ccce303bc0ef33b3023c0bc02c334c020c0bf02
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 14797029217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333c0bf02c334302cc08c0e
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 16077029217
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7cf1c3c4cf10fc70f030c4c3000c303003c00f1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fccce303bc0ef33b3023c0bc0203370cd0c0bf02
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 17357029217
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc70f003c4c3000c303003c30f1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03ff038ccef338f02fc08302c334c02cc08c0e
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 22477029217
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f3c43f1cfc40f1c3c40f000c0c30c3c0cf1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce3c0bf02c334302cc08c0e
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 717189217
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc302cc08f02c3c40cd00c0c3003c70cd
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 717349217
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333038033c308f02030800e0c080cdc3340f100c0c30c3c7302
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 717509237
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c4c0c00c303030c00f1
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f03b03303cff020c0b3023c08c0e
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 717509257
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 717509277
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200cf00203370cd03c403030c0c0cc3c4302
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 717509297
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3303b3023c0b033c3370f10334c0c00c0c3003c4302
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 717509337
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3c70f133c40cd303000cc030c3000c3030f0c00f1
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cff0ecc38f0ec0ccc0ef038f020c0b302fc0830e
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 717509457
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030f00f1
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c0e
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 717509477
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f02303bc0203370cd03c403030c0c3cc3c4302
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 717509497
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0c080cdc334ccd30f00f100c0c30f0c30f1
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0ec0cfc330c3b30e3c0bf023038f0e
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 717829237
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030c330cc0300330000c0c030cc0c30330
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c730f1033c400f1f30303c0ccf03030f1
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c1741tll c1741tlr
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cfc033303ccf30e0cc3b330e300cc300eccc08f302f03343cf1cf3c4c0cd0cc08f00e
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 717829257
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e300ccc0cd0cc0830c200c300331000c330300303000f1
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 717829277
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303373ff0cf3c333f0030333330cfcc00c30000c33030cf0c330f0
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccccf330f038c033330cc0f020fc08030230f34cfcd0cc08300e
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 717829297
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c73ff00303333f0cf3c033f00ffc330f0cfcc030f0cf0c00030cc0c00c30cccc03cf0
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cccc33303ccccc330f038c03300ccc3f020cc080f0203f34cccd00f34c3cd33f34300e
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
