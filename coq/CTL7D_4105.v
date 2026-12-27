(* CTL7D_4105.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4105) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1RA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1LA1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD0LD_1LE0LE_1RF0LD_1LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD0RD_1RE0RE_1LF0RD_1RA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_02 : ~halts (TM_from_str "1RB1RA_1LC1LG_---0LD_1RE1LD_1RF0LC_0LG0RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_---0RD_1LE1RD_1LF0RC_0RG0LF_0RB0LA") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_03 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RF1RD_1RA0RE_1LC0RC_---1LB_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LF1LD_1LA0LE_1RC0LC_---1RB_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_04 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_06 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RB_1LE1RG_1LF0LE_0LA1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD0LB_1RE1LG_1RF0RE_0RA1RA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_07 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0RE_1LB1LG_1RF0RB_1LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0LE_1RB1RG_1LF0LB_1RG---_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4105_08 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD0LG_1RA0LE_1LC0LF_1LE0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD0RG_1LA0RE_1RC0RF_1RE0LB_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LA_1LE1LD_---1LF_0LG1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RA_1RE1RD_---1RF_0RG1LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LD_1RE0LD_0LC0RF_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1LD1RD_1LE0RD_0RC0LF_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1LC_0RB0LE_1LF0LD_0LG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1RC_0LB0RE_1RF0RD_0RG0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_12 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD1RC_1LE0RG_1RD0LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RD_1LD1LC_1RE0LG_1LD0RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_13 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE0LF_0RA1RE_0LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE0RF_0LA1LE_0RC0RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_14 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_0RE1LF_1LA1RE_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_0LE1RF_1RA1LE_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4105_15 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_0LG0RE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_16 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LC1LD_1LE0LA_1RA1LF_0LG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_0RC1RD_1RE0RA_1LA1RF_0RG0LA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_17 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_1LC0LG_0RA0RB_1LF1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_1RC0RG_0LA0LB_1RF1LE_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4105_18 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RD_1RE0RA_1LF1RG_1RC0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LD_1LE0LA_1RF1LG_1LC0RB_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_19 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RD_1RF0LE_1RC1LE_---0RB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LD_1LF0RE_1LC1RE_---0LB_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_20 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1LC_---1LE_1RB0LF_1LE1LC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD1RC_---1RE_1LB0RF_1RE1RC_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_21 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD1LG_0LE0RF_0LF1LE_0RB1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD1RG_0RE0LF_0RF1RE_0LB1RC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_22 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_1RF0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_1LF0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_23 : ~halts (TM_from_str "1RB1RC_0LC0LD_1LF1RD_0RE1RG_0RB1RB_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_1RF1LD_0LE1LG_0LB1LB_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4105_24 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_1LC---_0RA0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1RA1RD_0RE0RB_1RC---_0LA0LG_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
