(* CTL7D_4702.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4702) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4702_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE0LD_0LB0LC_1RF0LE_1RF0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE0RD_0RB0RC_1LF0RE_1LF0LB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
