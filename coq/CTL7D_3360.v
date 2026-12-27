(* CTL7D_3360.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3360) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LA0RF_---1LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RA0LF_---1RG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_01 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LC_0LE1LA_1RF1RG_1RE0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RC_0RE1RA_1LF1LG_1LE0LB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LD_1RB0LF_1RF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RD_1LB0RF_1LF0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB1LD_1LE0LC_1RF0LG_---1LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LB1RD_1RE0RC_1LF0RG_---1RA_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_04 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RG_0LB0LE_1RF0LE_0RC---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LG_0RB0RE_1LF0RE_0LC---_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_05 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD1RE_0RA1LD_1RA1LB_---0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD1LE_0LA1RD_1LA1RB_---0RG_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_06 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0RG_1RA0LE_1RD0LF_0LB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0LG_1LA0RE_1LD0RF_0RB1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_07 : ~halts (TM_from_str "1RB0RE_1RC1LE_0RD0RG_1LA---_1RA0LF_1LE0LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_0LD0LG_1RA---_1LA0RF_1RE0RG_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_08 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RE_1LE1LA_1RA0RG_1RF0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LE_1RE1RA_1LA0LG_1LF0RC_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_09 : ~halts (TM_from_str "1RB0RF_0LC---_1RE1LD_1LC0LG_1LE1LA_0RG1RF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LE1RD_1RC0RG_1RE1RA_0LG1LF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1RE1LB_1LA1LF_1LG0LE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_1LE1RB_1RA1RF_1RG0RE_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_11 : ~halts (TM_from_str "1RB0RF_0LC1RB_---1RD_1LE1LG_1RA1LD_1RA1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_---1LD_1RE1RG_1LA1RD_1LA1LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_12 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LA_0RG1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RA_0LG1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_13 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RG_1RE1LA_1LF0LC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LG_1LE1RA_1RF0RC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_14 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1RE1LB_1LF0LA_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1LE1RB_1RF0RA_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_15 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RA_1LE1LA_1LB0LD_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LA_1RE1RA_1RB0RD_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_16 : ~halts (TM_from_str "1RB0RF_0RC1LE_0LD---_1LE1RG_1RD1LF_1LE0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_0RD---_1RE1LG_1LD1RF_1RE0RB_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_17 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LD_1RE1LG_1LB0LA_1RD0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1LD0RD_1LE1RG_1RB0RA_1LD0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_18 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LA_0LE0RE_1LA1LE_1RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RA_0RE0LE_1RA1RE_1LG0RC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_19 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_0LE1LA_1LA1LE_0RG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RE_0RE1RA_1RA1RE_0LG0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_20 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_1RC0LG_1RA0LF_1LE1RC_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE0RD_1LC0RG_1LA0RF_1RE1LC_0RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_21 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LE1RD_0LB1LD_1RA0RG_1RE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RE1LD_0RB1RD_1LA0LG_1LE1RE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE0LA_1RE1LD_1LA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0LE0RA_1LE1RD_1RA1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA1LD_0LE---_0RA1LF_0LG0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA1RD_0RE---_0LA1RF_0RG0LG_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3360_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_1LA1RF_0RC1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_1RA1LF_0LC1LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
