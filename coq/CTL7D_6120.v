(* CTL7D_6120.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6120) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_1RB0LE_1LF1LE_0RB0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_1LB0RE_1RF1RE_0LB0RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_01 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_1RE0LD_0LF1RG_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_1LE0RD_0RF1LG_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_02 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_1RE0LD_1LF1RG_---0RC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_1LE0RD_1RF1LG_---0LC_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_03 : ~halts (TM_from_str "1RB1RC_1LC1RA_0LE1LD_1LE0LD_1LF0RE_0RB0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0RE1RD_1RE0RD_1RF0LE_0LB0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_04 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LE0LD_0RC0LG_1LF0LC_1RG0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RE0RD_0LC0RG_1RF0RC_1LG0LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_05 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RD_0LE1RE_0RG0LF_1LE1LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LD_0RE1LE_0LG0RF_1RE1RG_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_06 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD1LG_1LE1RD_---1LF_0RD0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD1RG_1RE1LD_---1RF_0LD0RC_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1LF_0LE1LE_0LD1RA_1LG---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD1RF_0RE1RE_0RD1LA_1RG---_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_08 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LE1RA_1RC1LF_0RD0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1RE1LA_1LC1RF_0LD0RE_0RA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_09 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_0LE---_1LE0RF_0RG0RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_0RE---_1RE0LF_0LG0LF_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_0RB---_1LF0RG_1LE1LB_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_0LB---_1RF0LG_1RE1RB_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_11 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1RE---_0RB0RE_1LG1LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1LE---_0LB0LE_1RG1RG_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_12 : ~halts (TM_from_str "1RB1RD_1RC0RD_1RD1RA_1LE1RF_---0LA_1RC0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1LD1LA_1RE1LF_---0RA_1LC0RG_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_13 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA---_0RB1LE_0LD0LF_0RF1LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA---_0LB1RE_0RD0RF_0LF1RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_14 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD---_0RB1LE_0LD0LF_0RG1LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD---_0LB1RE_0RD0RF_0LG1RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_15 : ~halts (TM_from_str "1RB1RE_0LC0RG_0LA1LD_0RA0LF_1RA0RF_---0LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0RA1RD_0LA0RF_1LA0LF_---0RG_0LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_16 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LB_0RD0RA_0RG1RF_0RA1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RD1RB_0LD0LA_0LG1LF_0LA1RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_17 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD0LB_1RE1LF_1LG0RF_1RA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RD0RB_1LE1RF_1RG0LF_1LA0LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LG1LD_1RC1LE_1LF0RA_1LB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RG1RD_1LC1RE_1RF0LA_1RB0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_19 : ~halts (TM_from_str "1RB1RE_1LC1LB_---0LD_1RE0LA_0RF1RA_1LF0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---0RD_1LE0RA_0LF1LA_1RF0RG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_20 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RG0LD_1RE0LA_0RF1RA_1LF0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LG0RD_1LE0RA_0LF1LA_1RF0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_21 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_1LA0RF_0RE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_1RA0LF_0LE0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RG1LD_1LE0LC_1RF0LB_0RD1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LG1RD_1RE0RC_1LF0RB_0LD1LB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_23 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0LF_0RG1LB_1RF0RD_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD0RF_0LG1RB_1LF0LD_1LA0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6120_24 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1RD_1RC0RF_1LG1LC_0RD1RA_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RE1LD_1LC0LF_1RG1RC_0LD1LA_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
