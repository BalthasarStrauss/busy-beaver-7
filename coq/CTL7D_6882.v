(* CTL7D_6882.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6882) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LD1RA_0RF1LA_0LC1RF_0RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RD1LA_0LF1RA_0RC1LF_0LB0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6882_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LF0RA_1LA0LC_1LA1RE_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RF0LA_1RA0RC_1RA1LE_1RG0LB_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0RA_1RE0LE_0RG0LF_1LD1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LF0LA_1LE0RE_0LG0RF_1RD1RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LG1RD_---0RE_0RF0LC_1LF1LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RG1LD_---0LE_0LF0RC_1RF1RA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6882_04 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RA_0LG0LE_1RF1RG_1LG0RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LA_0RG0RE_1LF1LG_1RG0LG_0LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_05 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0RG_0LE0RE_1LA0LF_1LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0LG_0RE0LE_1RA0RF_1RD---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RC_1LE0RB_0LF0LD_1RE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LC_1RE0LB_0RF0RD_1LE1RG_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6882_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_0RC1LC_1RF0LD_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_0LC1RC_1LF0RD_0LG1LB_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_08 : ~halts (TM_from_str "1RB1LD_1RC1RA_1RD0LD_1RE0LA_0RF0RG_1LF1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1LD0RD_1LE0RA_0LF0LG_1RF1RB_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_09 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LC1LA_1RB0RE_0RG1RF_1LB0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1RC1RA_1LB0LE_0LG1LF_1RB0LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_10 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RD_1RE---_1RF1LG_1LA0RA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LD_1LE---_1LF1RG_1RA0LA_0RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_11 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RD_1RE---_1RF1LG_1LA0RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LD_1LE---_1LF1RG_1RA0LA_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6882_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD1RG_1RE0LF_0LF1RC_0LA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD1LG_1LE0RF_0RF1LC_0RA1RE_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_0LA0RB_1LD1RG_0RE1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LF_0RA0LB_1RD1LG_0LE1LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RE_0LA---_1RF0LG_1RA0RD_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LE_0RA---_1LF0RG_1LA0LD_0RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_15 : ~halts (TM_from_str "1RB1LE_0RC1LG_0LD0RD_1LA0LF_1RA1LB_1LC---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_0RD0LD_1RA0RF_1LA1RB_1RC---_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_16 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LE_1LD1LA_0LF0RC_---1LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RE_1RD1RA_0RF0LC_---1RG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_17 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LB_0LG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RB_0RG---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_18 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0RC_0LG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0LC_0RG---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_19 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA---_0RE1RD_0RF0RA_0RG0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA---_0LE1LD_0LF0LA_0LG0RG_1RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_20 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RC_0LA1RF_1RB0LB_0LB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LC_0RA1LF_1LB0RB_0RB0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_21 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RC_0LA1RF_1RB0LB_0RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LC_0RA1LF_1LB0RB_0LB0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_22 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RF_0LA1RE_1RB0LB_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LF_0RA1LE_1LB0RB_0LG1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_23 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA0LD_1LC0RF_0RD0LC_1RD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA0RD_1RC0LF_0LD0RC_1LD1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6882_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RA0LG_---1RF_0LF1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LA0RG_---1LF_0RF1LA_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
