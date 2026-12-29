(* CTL7D_6179.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6179_00 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF0RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF0LA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6179_01 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1LD0RC_1LE1LA_0RG1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1RD0LC_1RE1RA_0LG1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
