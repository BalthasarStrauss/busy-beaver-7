(* CTL7D_3351.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3351) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RE_1LA1LE_1RG0RA_0RC---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1LE_1RA1RE_1LG0LA_0LC---_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1RF_1RE0LA_1RB1RC_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD1LF_1LE0RA_1LB1LC_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_0LA1RA_1LF0RD_1RD0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LG_0RA1LA_1RF0LD_1LD0RC_1RA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_03 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LC_0RA0RG_1LA1RD_1RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RC_0LA0LG_1RA1LD_1LA1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LE_1LC0RG_1RC1LF_0RA0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RE_1RC0LG_1LC1RF_0LA0RC_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0LA_1RE0LE_1LF0LB_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0RA_1LE0RE_1RF0RB_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1LA_1LE1RE_1LF0LB_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1RA_1RE1LE_1RF0RB_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA1LD_1LA0LG_1RB1LA_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RA1RD_1RA0RG_1LB1RA_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LC_1LA0LG_1LA0LA_1RB0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RC_1RA0RG_1RA0RA_1LB0RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3351_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LC_1LA1RA_0LD1LE_0RG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RC_1RA1LA_0RD1RE_0LG0LC_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LG_1LE1RB_1LA0LF_1LC---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RG_1RE1LB_1RA0RF_1RC---_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_13 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RF_0RE0RB_1LF1LA_0LA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LF_0LE0LB_1RF1RA_0RA0LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1RE0RD_0LB0LA_1LE1LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1LE0LD_0RB0RA_1RE1RG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_15 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1RA0LC_1LA0RF_1RE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1LA0RC_1RA0LF_1LE1LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RA_0LE0RA_1LG1RF_0RE---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LA_0RE0LA_1RG1LF_0LE---_0RA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_17 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1LE1RF_1RA1LA_1RE1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LG_1RE1LF_1LA1RA_1LE1LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RE_1LA0LA_1RA0LD_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LE_1RA0RA_1LA0RD_0RC1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RE_0LA1LD_1RF0LG_1LD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1LE_0RA1RD_1LF0RG_1RD1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_20 : ~halts (TM_from_str "1RB0LE_1LB0LC_1LD1LG_1LE---_0RE0RF_1RA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0RC_1RD1RG_1RE---_0LE0LF_1LA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_21 : ~halts (TM_from_str "1RB0LE_1LB1RC_0LF0RD_1LE1RG_1LA0LA_---0RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0RF0LD_1RE1LG_1RA0RA_---0LA_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_22 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RC1LA_1RD0LD_1RG1LF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0RF1LD_0LC1RA_1LD0RD_1LG1RF_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_23 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0RC_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0LC_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3351_24 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_0LE0RE_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LD_0RE0LE_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
