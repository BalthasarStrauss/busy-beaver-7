(* CTL7D_5048.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5048) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_00 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RB_1LE0LD_0LF1LA_1LB1LE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LB_1RE0RD_0RF1RA_1RB1RE_1LC0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0LG0LE_0LF0RF_0LC0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0RG0RE_0RF0LF_0RC0RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0RF0LE_0LG1LD_1LE0LD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0LF0RE_0RG1RD_1RE0RD_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LF0LE_1LF1LD_0RG0RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RF0RE_1RF1RD_0LG0LD_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RB1LE_1RB0LF_1RA0LE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LB1RE_1LB0RF_1LA0RE_1LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LG1LC_1LD0RF_0RA0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_0RG1RC_1RD0LF_0LA0RA_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1LF_1RE0LB_0RA0LE_1RG1RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1RF_1LE0RB_0LA0RE_1LG1LF_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_07 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_1RE0LB_0RA0LE_1RG1RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_1LE0RB_0LA0RE_1LG1LF_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_08 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RF_1LE1RB_1LB0LE_1RC0LA_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LF_1RE1LB_1RB0RE_1LC0RA_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5048_09 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LE_1RA0LC_1RD1LF_0LG0RB_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RE_1LA0RC_1LD1RF_0RG0LB_0RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_10 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RA_0LE0RE_1RC0LF_0LG1LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LA_0RE0LE_1LC0RF_0RG1RD_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_11 : ~halts (TM_from_str "1RB---_1RC1RE_0RD1RA_1LD0RB_0LC1RF_1LG0RE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD1LA_1RD0LB_0RC1LF_1RG0LE_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_12 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LE_1RG0LC_1LF0RA_0LC0LF_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RE_1LG0RC_1RF0LA_0RC0RF_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_13 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RF_1LE1RA_0RB0LF_1RE1LG_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD1LF_1RE1LA_0LB0RF_1LE1RG_0RE1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_14 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_15 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1LE_1LA1RE_1RF0LC_1RD0RG_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1RE_1RA1LE_1LF0RC_1LD0LG_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5048_16 : ~halts (TM_from_str "1RB0LA_0RC0LA_1RD0LC_1LE0RF_1LC0LE_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_1LD0RC_1RE0LF_1RC0RE_0LG---_1LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5048_17 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RC_1LE0LB_---1LF_0LA0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LC_1RE0RB_---1RF_0RA0RD_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5048_18 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD0RA_1LE---_1RC1LF_0LG1LA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD0LA_1RE---_1LC1RF_0RG1RA_1RD1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1LD_1LE1RB_0RG0RF_1LC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD1RD_1RE1LB_0LG0LF_1RC1LF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1LD_1LE1RB_1RA0RF_1LC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD1RD_1RE1LB_1LA0LF_1RC1LF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_21 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RA---_1LC0RG_1LF1LA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RF0RD_1LA---_1RC0LG_1RF1RA_0LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5048_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RA1LD_0LC1LF_0RD1RB_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LA1RD_0RC1RF_0LD1LB_1RA1RG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5048_23 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RD1LC_---1LE_1LA0RF_1RE0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LD1RC_---1RE_1RA0LF_1LE0LG_0LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5048_24 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LE1LA_1RG0RB_---0LF_1RA0RD_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RE1RA_1LG0LB_---0RF_1LA0LD_0LF1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
