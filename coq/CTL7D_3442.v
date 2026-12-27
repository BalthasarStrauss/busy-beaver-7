(* CTL7D_3442.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3442) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LF_1LA0RG_1LD1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1RC0RF_1RA0LG_1RD1RD_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD1LB_1RE0LC_0RD1RF_1LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD1RB_1LE0RC_0LD1LF_1RG1LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LA0LD_1RA0LF_1LC1RF_0RE1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RA0RD_1LA0RF_1RC1LF_0LE1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_03 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RA0LD_0LB0LF_1RA1LE_1LD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0LA0RD_0RB0RF_1LA1RE_1RD0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_04 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LE1LD_0RA---_0LF1LE_1RG0LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RE1RD_0LA---_0RF1RE_1LG0RG_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA1LD_1LB0LC_1LA0RF_1RG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA1RD_1RB0RC_1RA0LF_1LG1LD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LF_1RA0RG_0LE0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RF_1LA0LG_0RE0RD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_07 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LC_0RG0RE_1LF0LF_1RD0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RC_0LG0LE_1RF0RF_1LD0RE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_08 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD1RE_0RA1LD_1RA1LB_---0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD1LE_0LA1RD_1LA1RB_---0RG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_09 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RG_1RB0LE_1LD0LF_1LE1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD0LG_1LB0RE_1RD0RF_1RE1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LE_0RB0LE_0LF1LF_0LC0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RE_0LB0RE_0RF1RF_0RC0LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_11 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RD_1LE0LF_1RA0LD_1LA1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0LD_1RE0RF_1LA0RD_1RA1RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_12 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0RF_0RC1LE_1LF1LC_1RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0LF_0LC1RE_1RF1RC_1LB0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_13 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LE1RD_1LB0RD_1RA0LE_0RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1RE1LD_1RB0LD_1LA0RE_0LG0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_14 : ~halts (TM_from_str "1RB0RF_0LC0LF_---1RD_1LE1LG_1RA1LD_1RA1RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_---1LD_1RE1RG_1LA1RD_1LA1LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_15 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD1LD_0LE1LE_1LC1RA_0RG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1LD1RD_0RE1RE_1RC1LA_0LG1RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_16 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LA_1LE0RF_0LA0LD_1LD1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RA_1RE0LF_0RA0RD_1RD1LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_17 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LG_0LC1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RG_0RC1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_18 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_0RE1RA_1LF1RE_0LG0LA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_0LE1LA_1RF1LE_0RG0RA_0RA1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_19 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD1RA_1LE1LF_1RA1LF_0RB0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD1LA_1RE1RF_1LA1RF_0LB0RD_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_20 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD---_0RE0LD_1LF1LE_1LG0LD_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD---_0LE0RD_1RF1RE_1RG0RD_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_21 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0LD_0RE1LG_1LF1RD_1LA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD0RD_0LE1RG_1RF1LD_1RA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_22 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_0LE0RE_1LA1LE_1RG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RE_0RE0LE_1RA1RE_1LG0RC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_23 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LC_0LE1RB_1RE0RF_0RG1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RC_0RE1LB_1LE0LF_0LG1LA_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3442_24 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1RE1LC_1LG0LA_1RG1RF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1LE1RC_1RG0RA_1LG1LF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
