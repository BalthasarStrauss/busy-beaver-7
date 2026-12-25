(* CTL7D_333.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 333) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0LC_1LA0LA_0LF0RG_0LC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0RC_1RA0RA_0RF0LG_0RC---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0LC_1LA0LA_1LF0RG_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0RC_1RA0RA_1RF0LG_1LC---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RA_1LA0LD_1LF1LG_0LA1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LA_1RA0RD_1RF1RG_0RA1LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RA_1LA0LD_1LF1LG_0LA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LA_1RA0RD_1RF1RG_0RA1LF_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RE_1LA0LA_0LF0RG_0LC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LE_1RA0RA_0RF0LG_0RC---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LA_0LA1RG_1LF1RB_1RD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1RA_0RA1LG_1RF1LB_1LD0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LC_0LA1LF_1LA0LF_0RA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1RC_0RA1RF_1RA0RF_0LA1RG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LC_0LA1LF_1LA0LF_0RA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1RC_0RA1RF_1RA0RF_0LA1RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LE_0LA1LF_1LA0LF_0RA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1RE_0RA1RF_1RA0RF_0LA1RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LG_0LA1LF_1LA0LF_0RA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1RG_0RA1RF_1RA0RF_0LA1RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RG_1RE1LD_1LA1LC_1RB0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD1LG_1LE1RD_1RA1RC_1LB0LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1RF_1LD1RE_1LC0LA_1LG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD1LF_1RD1LE_1RC0RA_1RG1LA_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_333_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LE0RG_1LA0LD_1RG0RC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RE0LG_1RA0RD_1LG0LC_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LD_1LA0LC_1LA---_1RG0RD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RD_1RA0RC_1RA---_1LG0LD_1RD1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LG_0LA0RG_1LA0LF_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RG_0RA0LG_1RA0RF_0LD1LA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_333_15 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LG_1RE0LB_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RG_1LE0RB_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RE_0LA0LD_1RA0LB_1LC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LE_0RA0RD_1LA0RB_1RC1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_333_17 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_0LA0RE_0LB0LC_0RD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RA_0RA0LE_0RB0RC_0LD0LG_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_18 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LB_1LA0LG_1LA---_1RC0RD_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RB_1RA0RG_1RA---_1LC0LD_1RD0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_19 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA1RA_0LB0LA_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RF_0RA1LA_0RB0RA_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_20 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LA_1LD0LA_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LA_0RA0RA_1RD0RA_0LG---_1LC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LA_1LD0LA_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LA_0RA0RA_1RD0RA_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_22 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RA_0LB0LA_0RG---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LA_0RA1LA_0RB0RA_0LG---_1LD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RA_0LB0LA_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LA_0RA1LA_0RB0RA_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_333_24 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RE_0LB0LA_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LA_0RA1LE_0RB0RA_0LG---_1LC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
