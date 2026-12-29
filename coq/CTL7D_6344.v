(* CTL7D_6344.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6344) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6344_00 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD1RA_1LA---_0LG1LF_1LG0LA_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0LD1LA_1RA---_0RG1RF_1RG0RA_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6344_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RB_0LE0RC_1LF1LA_0LD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD0LB_0RE0LC_1RF1RA_0RD0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6344_02 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_0LD1RA_0RB1LF_1LA0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_0RD1LA_0LB1RF_1RA0RB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6344_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD0LG_0RE---_1LF0LA_0LF1RC_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD0RG_0LE---_1RF0RA_0RF1LC_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6344_04 : ~halts (TM_from_str "1RB1RG_1LC0RG_---0LD_1LE0LF_1RF1LB_0RF1RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_---0RD_1RE0RF_1LF1RB_0LF1LA_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6344_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
