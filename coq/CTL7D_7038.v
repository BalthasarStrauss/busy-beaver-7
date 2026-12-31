(* CTL7D_7038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7038_00 : ~halts (TM_from_str "1RB0RA_0LC0RE_0RF1LD_0LE0LF_1RA0LC_1RE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0LF1RD_0RE0RF_1LA0RC_1LE0RG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_01 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0RD_1LA0LE_1LG1LF_1LC---_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD0LD_1RA0RE_1RG1RF_1RC---_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0RD_0RF1RC_0LF1LC_1LG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0LD_0LF1LC_0RF1RC_1RG0RB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1LB_0RA0LE_---1LF_1LG1RD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD1RB_0LA0RE_---1RF_1RG1LD_1LA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_04 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LE1LA_1LA0RB_---0RF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RE1RA_1RA0LB_---0LF_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RC_1LE0LC_---1LF_1LG0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD1LC_1RE0RC_---1RF_1RG0RD_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1LD_1RA1RB_---0RF_0RG0LB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD1RD_1LA1LB_---0LF_0LG0RB_1RG1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1LC_0RE1LC_1RA1RF_0RE1RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1RC_0LE1RC_1LA1LF_0LE1LG_1LD0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RA1LB_1RB0LC_0RF0RG_0LB---_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LA1RB_1LB0RC_0LF0LG_0RB---_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_09 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD---_1RE0LF_1RF0RG_1LD1LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1LD---_1LE0RF_1LF0LG_1RD1RF_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_10 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RB_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LB_0LD1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_11 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RC_0RD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LC_0LD1LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_12 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RG_0RD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LG_0LD0RG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_13 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RC_1RA0LF_1LA1LD_1LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LC_1LA0RF_1RA1RD_1RG0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_14 : ~halts (TM_from_str "1RB0RE_0RC1LG_0LD0RD_1LA0LF_1RB1LF_1LC0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0RD0LD_1RA0RF_1LB1RF_1RC0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_15 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RG_1RA1LD_0LF1RE_1RD1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB1LG_1LA1RD_0RF1LE_1LD1RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_16 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1RA_1RA0LA_0LB1RE_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1LA_1LA0RA_0RB1LE_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_17 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA0RD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA0LD_0LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_18 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_19 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1RA0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1LA0RE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_20 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LF0LD_1RE0LB_0RC---_1RA1RG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RF0RD_1LE0RB_0LC---_1LA1LG_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LA---_0RA0RE_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RA---_0LA0LE_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_22 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA1LD_1RB0LD_1LF0RC_---1RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA1RD_1LB0RD_1RF0LC_---1LG_1LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7038_23 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD---_1LE1LA_1LA1LE_0RD0LD_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD---_1RE1RA_1RA1RE_0LD0RD_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7038_24 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD---_0LE1RA_0LB1LF_1RE1LE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD---_0RE1LA_0RB1RF_1LE1RE_1RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
