(* CTL7D_5194.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5194) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1RB_1RF1RA_0RB0RF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1LB_1LF1LA_0LB0LF_1RD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_01 : ~halts (TM_from_str "1RB---_1LC1LG_0LF0RD_0RE1RD_1RC0RG_0LA1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RF0LD_0LE1LD_1LC0LG_0RA1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_02 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LA_0RE0RD_0LB1RG_1LD0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RA_0LE0LD_0RB1LG_1RD0RG_1RB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LE0LD_1RC0LF_0RE1RB_0LA0LG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RE0RD_1LC0RF_0LE1LB_0RA0RG_1RC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LC0LD_1RE1LE_0LF0LE_1RA1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RC0RD_1LE1RE_0RF0RE_1LA1RA_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1LG1LE_0RF0LB_1LF1RB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LG_1RG1RE_0LF0RB_1RF1LB_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_0RA0LC_0RF1RD_1LF1LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_0LA0RC_0LF1LD_1RF1RG_1LG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_07 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE1RF_0LF0LG_1LB1RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE1LF_0RF0RG_1RB1LA_1RE1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_08 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1RE_1LE1RD_1RB0LF_0LD0LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1LE_1RE1LD_1LB0RF_0RD0RG_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_09 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1RE_1LE1RD_1RB0LF_0LD0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1LE_1RE1LD_1LB0RF_0RD0RG_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB0LG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB0RG_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_1LG1LD_1RB0LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_1RG1RD_1LB0RF_0RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_12 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RG_1LE1LA_0LE1LF_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LG_1RE1RA_0RE1RF_0RA0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0RE1RE_0LG1LF_0LD0LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0LE1LE_0RG1RF_0RD0RE_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LF0LE_1RD1LD_0RG1RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RF0RE_1LD1RD_0LG1LG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1RF0LE_1RD0RF_0LC1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1LF0RE_1LD0LF_0RC1RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_16 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RB_0RA1LE_1RC0LF_1RG1LC_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LB_0LA1RE_1LC0RF_1LG1RC_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_17 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RB_1LE1RA_0LF0LE_0RG0LB_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LB_1RE1LA_0RF0RE_0LG0RB_1RF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_18 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RE_1LF1LC_1RA0LF_1LG0LD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LE_1RF1RC_1LA0RF_1RG0RD_0LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_19 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LB_0RD0RE_1LF1LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RB_0LD0LE_1RF1RB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_20 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LB_1LE1LB_0LE1LF_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RB_1RE1RB_0RE1RF_0RA0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5194_21 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1RC_1LE0RF_0LF1LE_0RC1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1LD1LC_1RE0LF_0RF1RE_0LC1LG_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_22 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RF_1LE0RD_1LD1LF_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0LF_1RE0LD_1RD1RF_1LC1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_23 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA1LD_1LE1RE_0RF0LC_---1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RA1RD_1RE1LE_0LF0RC_---1LG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5194_24 : ~halts (TM_from_str "1RB0LA_1RC0LF_1LD1RF_0LA0LE_0LA1LD_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1RD1LF_0RA0RE_0RA1RD_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
