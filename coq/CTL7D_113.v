(* CTL7D_113.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 113) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_00 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE0RF_1LC1LB_0LA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE0LF_1RC1RB_0RA1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_0LA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_0RA1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1RF_1LC1LB_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1LF_1RC1RB_0LC0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_113_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB1RC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_04 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LC1RD_0RA0LE_1LF1LF_1LD1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1RC1LD_0LA0RE_1RF1RF_1RD1RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_05 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD0LE_1RE0RF_1LC1LB_0LA---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD0RE_1LE0LF_1RC1RB_0RA---_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_06 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LD---_0RE1RA_1LF1LC_1LA0LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_0RD---_0LE1LA_1RF1RC_1RA0RB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_07 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LD---_0RE1RA_1LF1LE_1LA0LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_0RD---_0LE1LA_1RF1RE_1RA0RB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_08 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA---_1RE0RA_1LF0LF_0LB1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA---_1LE0LA_1RF0RF_0RB1RE_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_09 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0LE_1RE0LC_1RF1LC_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0RE_1LE0RC_1LF1RC_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_10 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE0LE_0RB1LF_0LA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LA_0RE0RE_0LB1RF_0RA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_113_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1RC_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_113_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_13 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0LE_1RE0RF_1LC1LB_0LA---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0RE_1LE0LF_1RC1RB_0RA---_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_14 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0LE_1RE0RF_1LC1LB_0LA---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0RE_1LE0LF_1RC1RB_0RA---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_15 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0LE_1RE0RF_1LC1LB_0LA---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0RE_1LE0LF_1RC1RB_0RA---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_16 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0LE_1RE1RF_1LC1LB_0RC---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0RE_1LE1LF_1RC1RB_0LC---_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_17 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0LE_1RE1RF_1LC1LB_0RC---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0RE_1LE1LF_1RC1RB_0LC---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_18 : ~halts (TM_from_str "1RB0RG_0RC1LC_0LD1LG_1RE0LF_1LD---_1LB0LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_0RD1RG_1LE0RF_1RD---_1RB0RD_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_19 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1LE_1RD0LC_0RF0LB_1RA1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD1RE_1LD0RC_0LF0RB_1LA1LE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_20 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1LE_1RD0LC_0RF0LB_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD1RE_1LD0RC_0LF0RB_1LA1LE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_113_21 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LF_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_22 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE0RF_1LC1LB_0LF1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE0LF_1RC1RB_0RF1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_23 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE0RF_1LC1LB_0LF1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE0LF_1RC1RB_0RF1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_113_24 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE0RF_1LC1LB_0LF1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE0LF_1RC1RB_0RF1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
