(* CTL7D_4454.v — 4 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4454) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4454_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD0RF_1LA1LE_0LG0LC_0RG---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RD0LF_1RA1RE_0RG0RC_0LG---_0RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4454_01 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LG_0LA---_1LF1RB_0RE1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RG_0RA---_1RF1LB_0LE1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4454_02 : ~halts (TM_from_str "1RB1RG_0LC---_0LE1LD_0RE0LF_1LF1RE_0RG1LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0RE1RD_0LE0RF_1RF1LE_0LG1RC_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4454_03 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LC1LD_1LE0LD_1LF0LA_1RE---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RC1RD_1RE0RD_1RF0RA_1LE---_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
