(* CTL7D_728.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 728) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LE1LF_1RG0LF_1LA1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RE1RF_1LG0RF_1RA1RC_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LE_1LD1LA_1RG0RA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RE_1RD1RA_1LG0LA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LA_1LA0LD_1LD0LC_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RA_1RA0RD_1RD0RC_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_1LE0RB_1LF1RE_1LA0LF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD---_1RE0LB_1RF1LE_1RA0RF_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0LG_1LE---_0LF1LD_1LA1LB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0RG_1RE---_0RF1RD_1RA1RB_0LA1LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA---_0LB0RA_1LG0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RA---_0RB0LA_1RG0RD_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA---_1RF1RG_1LF0LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA---_1LF1LG_1RF0RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_07 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1LE_0LA1LB_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1RE_0RA1RB_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_1LA---_0RD1LG_1LE0LA_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_1RA---_0LD1RG_1RE0RA_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RB_1LE---_0RF1LC_1LA1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LB_1RE---_0LF1RC_1RA1LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LB0RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RB0LD_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RG_1LA1LG_1LF---_1RG0LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LG_1RA1RG_1RF---_1LG0RC_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LF_1RE0RB_1LF1LA_0LB0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RF_1LE0LB_1RF1RA_0RB0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_0RE0RA_1LF0LA_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LB_0LE0LA_1RF0RA_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_14 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LE1LA_1LF0LC_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RA_1RE1RA_1RF0RC_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_15 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LC0RD_1LE1RF_1LA0LA_0RG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1RC0LD_1RE1LF_1RA0RA_0LG1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_16 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RD1RC_0LE1LD_1RF0LF_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LD1LC_0RE1RD_1LF0RF_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE1RD_1RF1RC_1LA0LA_1RG0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE1LD_1LF1LC_1RA0RA_1LG0RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_18 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RD1LB_1RA0RA_1LF0LG_1LA1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0LD1RB_1LA0LA_1RF0RG_1RA1RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_19 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RB1LA_1LG0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LB1RA_1RG0RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_20 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF0LD_1RE0LA_0RB1LC_0RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF0RD_1LE0RA_0LB1RC_0LC1RG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_21 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LB_0RF0RA_1LA1LG_1LC0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD1RB_0LF0LA_1RA1RG_1RC0RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_22 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA1LD_0LC1LF_0RD1RA_1LG---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LA1RD_0RC1RF_0LD1LA_1RG---_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_23 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD1RC_1LA1LG_0RA0LF_0LC0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD1LC_1RA1RG_0LA0RF_0RC0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_728_24 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RA---_1LB0LF_1RG0RB_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RG1RD_1LA---_1RB0RF_1LG0LB_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
