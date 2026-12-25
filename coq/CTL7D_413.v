(* CTL7D_413.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 413) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RC1LD_0RB0LA_1RG0RB_0LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LC1RD_0LB0RA_1LG0LB_0RD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD1LB_1RB0RB_0RF0LA_1RG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LD1RB_1LB0LB_0LF0RA_1LG0RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RF1LD_1LE---_0RA1LG_1LA0RB_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LF1RD_1RE---_0LA1RG_1RA0LB_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RE0LD_1RC0LB_1RA1RE_1LD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0LE0RD_1LC0RB_1LA1LE_1RD0LG_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD0LC_0LE0LD_1RE0RB_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD0RC_0RE0RD_1LE0LB_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LG1RD_---0RE_1LA1RE_0RC0LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RG1LD_---0LE_1RA1LE_0LC0RG_1RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RA1LD_1LE1LC_1RE0LA_1RG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LA1RD_1RE1RC_1LE0RA_1LG1RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_09 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE0LD_1LE1LG_1RB1RC_0RB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LE0RD_1RE1RG_1LB1LC_0LB0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LC0RG_0RA---_0RD0LB_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LE1RD_0RC0LG_0LA---_0LD0RB_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_1LC0LF_0RA0RB_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LE1RD_1RC0RF_0LA0LB_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_12 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1RD_0RE1RC_1LA0LE_1LD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LE1LD_0LE1LC_1RA0RE_1RD0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1RE1LD_1LA0RA_1RD0LD_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---0RD_1LE1RD_1RA0LA_1LD0RD_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RE1RD_---0RE_1LF0RA_1LA0LA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0LE1LD_---0LE_1RF0LA_1RA0RA_0RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_15 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1LD_1RE1LB_0RA1LF_0RD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1RD_1LE1RB_0LA1RF_0LD0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_16 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RD_1RA0LE_1RG1LF_0LC1LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0RD0LD_1LA0RE_1LG1RF_0RC1RF_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_17 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LF_0LE1RG_1RF0RB_1LC0LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RF_0RE1LG_1LF0LB_1RC0RA_0LE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_18 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RE_1LE1RC_0LA0RF_1LG0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LE_1RE1LC_0RA0LF_1RG0LB_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_19 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RG_1LE1RC_0LA0LD_1LA1RD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LG_1RE1LC_0RA0RD_1RA1LD_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_20 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RG_1LE1RC_0LA0LE_1LE0RB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LG_1RE1LC_0RA0RE_1RE0LB_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_21 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RA_1LE0RB_0LE0LA_0LG0LF_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LA_1RE0LB_0RE0RA_0RG0RF_1RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_22 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RC_0RE1RA_1LE0LA_1LD0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LC_0LE1LA_1RE0RA_1RD0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_23 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RC_1LE0RC_0LA1LA_0LE1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LC_1RE0LC_0RA1RA_0RE1RG_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_413_24 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1LE1RC_0LA0LE_1LE0RB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1RE1LC_0RA0RE_1RE0LB_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
