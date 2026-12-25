(* CTL7D_367.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 367) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_00 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LF1LE_0LG1LF_1RG1LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RF1RE_0RG1RF_1LG1RD_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_01 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LD_0LE0RE_0RA1RF_1LG0LF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0RD_0RE0LE_0LA1LF_1RG0RF_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_02 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1LE_1LC0RF_1LF0LC_1RG0RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1RE_1RC0LF_1RF0RC_1LG0LG_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_03 : ~halts (TM_from_str "1RB0LA_1RC0LA_0RD1LG_1RE1LF_1LF0RB_1LC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_0LD1RG_1LE1RF_1RF0LB_1RC1LF_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_367_04 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD1RC_0RE1RF_0LF0RB_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD1LC_0LE1LF_0RF0LB_1RA1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_05 : ~halts (TM_from_str "1RB0LA_1RC0LB_1LD1RG_1RE0LD_1RF---_1LB0RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_1RD1LG_1LE0RD_1LF---_1RB0LB_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_06 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RF_1LB1LE_1RE0LB_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LF_1RB1RE_1LE0RB_1LG---_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_07 : ~halts (TM_from_str "1RB0LA_1RC0LE_1LD1RA_1LE0LD_1RF0LG_0RB1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1RD1LA_1RE0RD_1LF0RG_0LB1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_367_08 : ~halts (TM_from_str "1RB0LA_1RC0LG_1RD---_1LE1RF_1LA1LA_0RF0RG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1LD---_1RE1LF_1RA1RA_0LF0LG_1LD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0RA_0LE1RF_1LA1RG_0RG---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD0LA_0RE1LF_1RA1LG_0LG---_1RG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0LA0LE_1LC1LD_0LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0RA0RE_1RC1RD_0RB1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0RE_0LC1LF_0LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0LE_0RC1RF_0RD0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_367_12 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---1RG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---1LG_0RE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_13 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD0RA_1LE1RE_0LE1LA_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD0LA_1RE1LE_0RE1RA_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_14 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RG_1LE0LD_0LF0LD_1RA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LG_1RE0RD_0RF0RD_1LA1RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_15 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RA_1LB1LE_0LG0LD_0RA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LA_1RB1RE_0RG0RD_0LA1RF_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_367_16 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RD_1RF1LE_1RC0LA_0RC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LD_1LF1RE_1LC0RA_0LC1LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_17 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD---_1LE1RG_1LF0LE_1RB1LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD---_1RE1LG_1RF0RE_1LB1RF_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_18 : ~halts (TM_from_str "1RB0LA_1RC1LB_0RD1LE_1LA1RF_---0LB_0RE1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_0LD1RE_1RA1LF_---0RB_0LE1LG_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_19 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RD_1RG1LE_1RG1RB_0LB0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LD_1LG1RE_1LG1LB_0RB0LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_20 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD0RC_0RE0LF_1LC0RF_---1LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD0LC_0LE0RF_1RC0LF_---1RG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_367_21 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0RE_0LE1LD_0RF1RG_1RC---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0LE_0RE1RD_0LF1LG_1LC---_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_367_22 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RF_1LB1RF_1RA1LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LF_1RB1LF_1LA1RE_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_23 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1LE0RG_1RF0LF_1RC0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1RE0LG_1LF0RF_1LC0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_367_24 : ~halts (TM_from_str "1RB0LB_0LC1RF_---1LD_1RE0LA_0RF0RD_0LG1RA_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_---1RD_1LE0RA_0LF0LD_0RG1LA_1RA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
