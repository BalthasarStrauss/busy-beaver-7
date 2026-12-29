(* CTL7D_6323.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6323) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_00 : ~halts (TM_from_str "1RB1RD_0RC1LB_0RD1RG_1LE---_0LF0LA_1LE0LE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_0LD1LG_1RE---_0RF0RA_1RE0RE_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_01 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE---_0RG0RF_1RD0RE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE---_0LG0LF_1LD0LE_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_02 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LG0LD_1RD1RE_1RF---_1LB1RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RG0RD_1LD1LE_1LF---_1RB1LA_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_03 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_1LE0LG_0RE1LB_0LE1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD1LA_1RE0RG_0LE1RB_0RE1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1RA_0RD0LG_1RC---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1LA_0LD0RG_1LC---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_05 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1RD_1RA0RE_1LA---_0RG0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1LD_1LA0LE_1RA---_0LG0LF_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_06 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LB1LD_0LE0LD_0RF0RC_0RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1RB1RD_0RE0RD_0LF0LC_0LA1LF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_07 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF0LA_0LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6323_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0RC1LF_1RA0LB_1RF0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0LC1RF_1LA0RB_1LF0RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
