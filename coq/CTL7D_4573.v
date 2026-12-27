(* CTL7D_4573.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4573) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4573_00 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1RD_0RF1LB_1RB---_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1LD_0LF1RB_1LB---_1LA0RG_1RF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
