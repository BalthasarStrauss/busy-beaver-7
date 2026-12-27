(* CTL7D_6098.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6098) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_00 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD1RC_1RE1RD_1LB1LA_1LE0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD1LC_1LE1LD_1RB1RA_1RE0RB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_01 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1LA_0LE0RE_0RF0LC_0RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD1RA_0RE0LE_0LF0RC_0LF0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_02 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_1LE1LA_1RC0LF_0RE1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD1LE_1RE1RA_1LC0RF_0LE1RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_03 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD1LE_1LC0RD_0RF0LA_0RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD1RE_1RC0LD_0LF0RA_0LB1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_04 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1RA_1LE---_0RE1LF_0RC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1LA_1RE---_0LE1RF_0LC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0LD_1LE---_1LA0LF_0LC0RA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE0RD_1RE---_1RA0RF_0RC0LA_0RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_---1RE_1RA0LF_0RE1LF_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_---1LE_1LA0RF_0LE1RF_0LF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_07 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD1RB_0LE0LD_1RE0LF_0RF0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD1LB_0RE0RD_1LE0RF_0LF0LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_08 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RE1LD_1LC0LF_0RG1LB_0LE0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LE1RD_1RC0RF_0LG1RB_0RE0RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_09 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD---_1LE1LA_0RA0LF_0LF0LE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD---_1RE1RA_0LA0RF_0RF0RE_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_10 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LE0LD_0LC0RF_1RF1LD_1RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_0RE0RD_0RC0LF_1LF1RD_1LG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1RE1LE_0LF0LD_0LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1LE1RE_0RF0RD_0RG0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_12 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0RE1LF_0RA---_1LG0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0LE1RF_0LA---_1RG0RC_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_13 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD1LB_0LG0LB_1RF0LD_0RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD1RB_0RG0RB_1LF0RD_0LA0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD1LB_0RB0RA_1RD0LF_0LG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD1RB_0LB0LA_1LD0RF_0RG0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_15 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LF1LD_1RA0LE_1RG0RB_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RF1RD_1LA0RE_1LG0LB_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_16 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RD0LD_1LE0RA_1LC0RF_1RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0LD0RD_1RE0LA_1RC0LF_1LG1LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_17 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RC_0RE1LD_0LF0RA_1LF1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD0LC_0LE1RD_0RF0LA_1RF1RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_18 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0LF_0RE0LD_1RA0RG_---1LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LA_1RD0RF_0LE0RD_1LA0LG_---1RC_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_19 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0LA1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_20 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1LE_1RC---_1RA0LF_0RA0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1RE_1LC---_1LA0RF_0LA0RG_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_21 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LD1LA_0LC1LE_1LF1LG_1RF0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RD1RA_0RC1RE_1RF1RG_1LF0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_22 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_0RE1LF_0LC1RA_0RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_0LE1RF_0RC1LA_0LA1RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_23 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RG_0RF0LE_0LD0LC_1LC0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1RD1LG_0LF0RE_0RD0RC_1RC0LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6098_24 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_---0LE_0RE1LB_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_---0RE_0LE1RB_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
