(* CTL7D_670.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 670) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LA0LD_1LE0LE_0RB0RG_1RB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RA0RD_1RE0RE_0LB0LG_1LB1LA_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1RE1LE_1RA0LC_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1LE1RE_1LA0RC_0RE1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_02 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0LD_1LE0LG_1LB1RA_---0RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1LE0RD_1RE0RG_1RB1LA_---0LC_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_03 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RF1LD_0LE---_1LA1LG_1LE1RF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LF1RD_0RE---_1RA1RG_1RE1LF_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LC0RD_1LA1LD_---0RC_1RF1RG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RC0LD_1RA1RD_---0LC_1LF1LG_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1LE0RC_0LA0LE_0LB1RD_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1RE0LC_0RA0RE_0RB1LD_0LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RF_---1LE_1LB0LB_1RA1LG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LF_---1RE_1RB0RB_1LA1RG_0RF0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RD_1RE1LG_1LA1RA_1LE0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD0LD_1LE1RG_1RA1LA_1RE0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1RE0LB_1RA---_0RG0RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1LE0RB_1LA---_0LG0LD_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_09 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RG_1LA1LD_---1LF_1RG1LB_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD0LG_1RA1RD_---1RF_1LG1RB_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_10 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RF_1RE0LE_1LA0RC_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1LF_1LE0RE_1RA0LC_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LG0LE_0LC1LF_1LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RG0RE_0RC1RF_1RA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_1LA0LD_1RC1RG_0LD1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_1RA0RD_1LC1LG_0RD1RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RB_1RD1LE_---0LF_1LB1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LB_1LD1RE_---0RF_1RB1RG_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RC_0RE0LG_1RF---_1LA0RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LC_0LE0RG_1LF---_1RA0LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_15 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0LD_1LA1LD_1RA1LA_1LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD0RD_1RA1RD_1LA1RA_1RG0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_16 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_1LA1LC_0LC1LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_1RA1RC_0RC1RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_17 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_1RA1LE_1LD0LF_1LA0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_1LA1RE_1RD0RF_1RA0RA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_18 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_0LE1RA_1LF0RE_1LA0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_0RE1LA_1RF0LE_1RA0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_19 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RE_1LB0RA_1LF1RE_0LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LE_1RB0LA_1RF1LE_0RG1RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_20 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RA_0LE1LD_1LF0LG_1LA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0RD0LA_0RE1RD_1RF0RG_1RA1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_21 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LF_1LE1LD_0RA0LC_1RE0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RF_1RE1RD_0LA0RC_1LE0RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_22 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LC0RD_---1RE_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RC0LD_---1LE_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_23 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_---0RB_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_---0LB_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_670_24 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_0RC0RG_1RF0RA_1LA0RE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE1LD_0LC0LG_1LF0LA_1RA0LE_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
