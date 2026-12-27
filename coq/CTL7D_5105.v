(* CTL7D_5105.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5105) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_---1LE_1RB0LF_1LE0LE_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_---1RE_1LB0RF_1RE0RE_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_---1LE_1RB0LF_1LE0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_---1RE_1LB0RF_1RE0RE_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_---1LE_1RB0LF_1RG0LE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_---1RE_1LB0RF_1LG0RE_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_---1LE_1RB0LF_1RG0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_---1RE_1LB0RF_1LG0RE_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RG_---1LE_1RB0LF_1RG0LE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LG_---1RE_1LB0RF_1LG0RE_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_05 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LE_1RF0LC_0LD0RA_0LD1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RE_1LF0RC_0RD0LA_0RD1LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD0RB_1RF0LE_1LD0LF_1LE0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD0LB_1LF0RE_1RD0RF_1RE0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_07 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RF_1LB0LE_1LG1LD_---0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0LF_1RB0RE_1RG1RD_---0LE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LG_0LE0RA_0RG0RF_1LD---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD0RG_0RE0LA_0LG0LF_1RD---_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0RD_1RA1LE_1LC0LD_1LE0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0LD_1LA1RE_1RC0RD_1RE0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_10 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LB1LD_1RA0LE_1RF1LE_0RD0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RB1RD_1LA0RE_1LF1RE_0LD0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_11 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RG_1RF1LE_---1LD_1RA0LB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RD0LG_1LF1RE_---1RD_1LA0RB_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_12 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RD_1RE1LD_0RA1LF_---0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LD_1LE1RD_0LA1RF_---0RD_0LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_13 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD---_1LE0LG_0LF0LE_1LA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD---_1RE0RG_0RF0RE_1RA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_14 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_0RF0LC_0LD0RA_1RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_0LF0RC_0RD0LA_1LA1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_15 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB1RB_1RE0LE_1LF0RA_1LD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_0RB1LB_1LE0RE_1RF0LA_1RD0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_16 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1LF_1LE0LE_1RB0LD_1RA0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1RF_1RE0RE_1LB0RD_1LA0LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5105_17 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD---_1LE1RB_0LF0LE_1LA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD---_1RE1LB_0RF0RE_1RA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
