(* CTL7D_5830.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5830) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE0RB_1LE1LA_0LF0RA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_1RE0LB_1RE1RA_0RF0LA_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_01 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RF_1LE1LA_0LF---_0RB0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LF_1RE1RA_0RF---_0LB0RG_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1LC_1LF1LE_---0RC_0RB1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1RC_1RF1RE_---0LC_0LB1RF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RD1RD_1RE1LD_1LC1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_0LD1LD_1LE1RD_1RC1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RB_0RE0RA_1RG1RF_0RB---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD0LB_0LE0LA_1LG1LF_0LB---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_05 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RC_1LE0RC_1LB0LE_0LA---_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD0LC_1RE0LC_1RB0RE_0RA---_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_06 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1RC_1LE0LF_1LD0RC_1LA0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_0LD1LC_1RE0RF_1RD0LC_1RA0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_07 : ~halts (TM_from_str "1RB0LG_0RC1LC_0LD1RF_1LE1LA_---0LA_1RD1RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_0RD1LF_1RE1RA_---0RA_1LD1LB_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_08 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF0LC_0RA---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF0RC_0LA---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_09 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0LF_1LD1LA_1RC0LF_0RB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0LD0RF_1RD1RA_1LC0RF_0LB1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_10 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1LE_1LE0RA_0RF1LD_---1RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1RE_1RE0LA_0LF1RD_---1LA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_11 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0RC_1LE1RF_1LF0LB_0RD1RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0LC_1RE1LF_1RF0RB_0LD1LG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_12 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_1LF0LE_0RG1RB_0LD0LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LC_1RF0RE_0LG1LB_0RD0RA_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_13 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RA_0RC0LE_---0LF_0LD1LB_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LA_0LC0RE_---0RF_0RD1RB_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_14 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0RF_1LB0LE_---0LF_1LD0RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD0LF_1RB0RE_---0RF_1RD0LA_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_15 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_0LF1LE_---0RF_1LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_0RF1RE_---0LF_1RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_16 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_0LE1LF_1RB1LD_---0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LG_0RE1RF_1LB1RD_---0RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1RD_1LD0LE_1RA0LA_1RC---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD1LD_1RD0RE_1LA0RA_1LC---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_18 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1RD_1RC1LA_1LA0LF_0RD0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1RE1LD_1LC1RA_1RA0RF_0LD0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_0RE1LC_1LB1LG_1LA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF0RD_0LE1RC_1RB1RG_1RA1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_20 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LG1RD_1LE---_1LA0LF_1LC1RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_1RG1LD_1RE---_1RA0RF_1RC1LE_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_21 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_1LE0LG_1LA0LA_1LC0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RF_1RE0RG_1RA0RA_1RC0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_22 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_23 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RF0LD_1LE---_1RF1LA_1LB0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0LF0RD_1RE---_1LF1RA_1RB0LG_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5830_24 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0LD_0LE---_1RF1LG_1RF0RA_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RF0RD_0RE---_1LF1RG_1LF0LA_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
