(* CTL7D_722.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 722) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_00 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LA1RE_1RG1RF_0RD1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RA_0RA1LE_1LG1LF_0LD1LD_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA1RA_1RE---_1LF0RC_1RA0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA1LA_1LE---_1RF0LC_1LA0RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0LB0LG_0RA0RF_0RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_0RB0RG_0LA0LF_0LG---_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_03 : ~halts (TM_from_str "1RB0LB_1RC---_1RD0RC_0LE0LA_0RB0LF_0LA0RG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1LD0LC_0RE0RA_0LB0RF_0RA0LG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_04 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1RF_0LA0RB_1LB0RC_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD1LF_0RA0LB_1RB0LC_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_05 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD0LE_1LE0RA_0LB1LF_1RE1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD0RE_1RE0LA_0RB1RF_1LE1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_06 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD---_1RF0LE_1LA1LE_0RA1RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD---_1LF0RE_1RA1RE_0LA1LG_1LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_07 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0RB_1LE0LD_1RA0LF_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0LB_1RE0RD_1LA0RF_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_08 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RF_1RF0RE_1RD0RG_1LF0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0RD0LF_1LF0LE_1LD0LG_1RF0RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_09 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1LA_1RE0RE_1RF0LA_1RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1RA_1LE0LE_1LF0RA_1LG1LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_0RE0RA_1LF0RG_0LB0RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_0LE0LA_1RF0LG_0RB0LB_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_11 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD1RG_1LE0RA_1LF0LE_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD1LG_1RE0LA_1RF0RE_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_12 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0RF_1RE---_1LF1LG_0RG0LE_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD0LF_1LE---_1RF1RG_0LG0RE_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LA_1RA0LE_0LD0LF_1RF1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0RA_1LA0RE_0RD0RF_1LF1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_14 : ~halts (TM_from_str "1RB0LC_0LB1LC_1RD0LA_1RF0RE_1RD1RG_1LB---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RC_1LD0RA_1LF0LE_1LD1LG_1RB---_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_15 : ~halts (TM_from_str "1RB0LC_0LC---_1LD1LC_1RE0LA_0RG0RF_1RC0RD_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RD1RC_1LE0RA_0LG0LF_1LC0LD_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_16 : ~halts (TM_from_str "1RB0LC_0LC0LD_0RD1LA_1RF1LE_0LD1LG_0RA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RD_0LD1RA_1LF1RE_0RD1RG_0LA0LC_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_17 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1LD_0LC1LG_1RF0RB_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA1RD_0RC1RG_1LF0LB_---0LA_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_18 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0LB_1LG1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0RB_1RG1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_19 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LC_1LA1RE_1RF0LE_1RG1RC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RC_1RA1LE_1LF0RE_1LG1LC_0LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_20 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD0LA_1LD0LE_1LA1RF_1RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LC_1LD0RA_1RD0RE_1RA1LF_1LG---_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_21 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0RF_1RF1RD_1LG0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0LF_1LF1LD_1RG0RB_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_22 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1RE1LA_0LF1LF_1RB0RG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_1LE1RA_0RF1RF_1LB0LG_1RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_23 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB0RC_1RF1LE_0LD1RC_0RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB0LC_1LF1RE_0RD1LC_0LG---_0LA1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_722_24 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD0RG_0RE1LB_1LG1LF_0LE---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD0LG_0LE1RB_1RG1RF_0RE---_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
