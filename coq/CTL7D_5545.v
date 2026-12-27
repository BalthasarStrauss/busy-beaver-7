(* CTL7D_5545.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5545) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_00 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD---_1LD1LE_0LE1RA_0RG0RB_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD---_1RD1RE_0RE1LA_0LG0LB_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_01 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD---_1LD1LE_0LE1RA_0RG0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD---_1RD1RE_0RE1LA_0LG0LB_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_02 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LB1LE_0LA0LF_1LG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RD1LC_1RB1RE_0RA0RF_1RG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_0LD0LB_0LG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_0RD0RB_0RG1RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_0LD0LB_0LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_0RD0RB_0RG1RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_0RG1LD_0LE---_1RA1LG_1LC0RE_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0LG1RD_0RE---_1LA1RG_1RC0LE_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LF0LD_1LE0RA_1RD0RG_0LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RF0RD_1RE0LA_1LD0LG_0RC0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_07 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LD1LB_0RE1LG_1RF1RA_1LC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0RD1RB_0LE1RG_1LF1LA_1RC1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RE0LD_0LE1LG_1LB1LF_---1RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LE0RD_0RE1RG_1RB1RF_---1LB_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_0LC1LE_0LF0RC_1RC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LA1RD_0RC1RE_0RF0LC_1LC0RG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0LD_0LE---_0RB0LG_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE0RD_0RE---_0LB0RG_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_11 : ~halts (TM_from_str "1RB0RB_1RC---_0LD0RE_1LG1LC_0RF1LF_0LC0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_0RD0LE_1RG1RC_0LF1RF_0RC0RG_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_12 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LD1RD_1RA1LE_---0LF_0RG1LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RD1LD_1LA1RE_---0RF_0LG1RF_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_13 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LC1LD_---1LE_1LF0RG_0RA0LE_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RC1RD_---1RE_1RF0LG_0LA0RE_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_14 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD1RF_1LE1LB_0LA0LD_1LG1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD1LF_1RE1RB_0RA0RD_1RG1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_15 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_16 : ~halts (TM_from_str "1RB0RC_0RC0RE_0RD0RB_1RE---_1LF0RC_1LF1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_0LD0LB_1LE---_1RF0LC_1RF1RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_17 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD0RB_0LD1RA_1LF0RG_0LE1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD0LB_0RD1LA_1RF0LG_0RE1RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_18 : ~halts (TM_from_str "1RB0RC_1LA---_1LD1RC_0LG1LE_1LF0LD_0RF0LA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RD1LC_0RG1RE_1RF0RD_0LF0RA_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_19 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1RD_1LD1RE_1LF0RE_1LG0LA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_---1LD_1RD1LE_1RF0LE_1RG0RA_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_20 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LG1RD_1LB0RF_1RF1LC_1LD0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_0RG1LD_1RB0LF_1LF1RC_1RD0LD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_21 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF0RB_1RE---_0RC0LF_1LG1LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LD_0RF0LB_1LE---_0LC0RF_1RG1RA_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_22 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LE0RD_1RC1LD_---0LF_0LG0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RE0LD_1LC1RD_---0RF_0RG0RE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_23 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RF1LD_1RE1LE_1RA0LF_0RG0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LF1RD_1LE1RE_1LA0RF_0LG0RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5545_24 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LF1LD_0LE---_0LF1LB_0RG0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RF1RD_0RE---_0RF1RB_0LG0RC_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
