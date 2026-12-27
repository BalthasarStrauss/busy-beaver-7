(* CTL7D_5324.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5324) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0RC_0LE0RE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0LC_0RE0LE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0RD_0LE1LD_1RF0LF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0LD_0RE1RD_1LF0RF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_02 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_0RE0RC_1LF0LC_1LG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RB_0LE0LC_1RF0RC_1RG1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_0RE0RC_1LF0LC_1LG1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RB_0LE0LC_1RF0RC_1RG1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1RC_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD1LC_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1RC_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD1LC_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_1LC0LF_1LF0LG_1RB1LA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RE0RD_1RC0RF_1RF0RG_1LB1RA_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_---0RC_0LF0RF_1RG0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_---0LC_0RF0LF_1LG0RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LG_---0RF_1LD1RF_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RG_---0LF_1RD1LF_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5324_09 : ~halts (TM_from_str "1RB---_1RC---_0RD0RG_0RE0RB_1LF0LE_0LF1RD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_0LD0LG_0LE0LB_1RF0RE_0RF1LD_1RG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_10 : ~halts (TM_from_str "1RB---_1RC---_1LD0LF_1RE0LE_0LE1LF_0LC1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD0RF_1LE0RE_0RE1RF_0RC1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_11 : ~halts (TM_from_str "1RB---_1RC---_1LD1RG_0RG0LE_0LE1LF_1LB0LF_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD1LG_0LG0RE_0RE1RF_1RB0RF_1RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5324_12 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE0RF_1LB1RE_0RG0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE0LF_1RB1LE_0LG0RC_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5324_13 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE0RF_1LB1RE_0RG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE0LF_1RB1LE_0LG1RE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5324_14 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE0RF_1LB1RE_0RG1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE0LF_1RB1LE_0LG1RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5324_15 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE0RF_1LB1RE_1RG1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE0LF_1RB1LE_1LG1RE_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_16 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RE_0LD1LB_0RF0RC_0RE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LE_0RD1RB_0LF0LC_0LE0LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_17 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RE_0LD1LB_0RF0RC_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LE_0RD1RB_0LF0LC_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_18 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LB_0RE1RG_1RF1RC_1LF1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RB_0LE1LG_1LF1LC_1RF1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_19 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_0LD1LE_0LA0LE_0RF1RC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_0RD1RE_0RA0RE_0LF1LC_------") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_20 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1LF_0RE0LB_1LC---_1RD1RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1RF_0LE0RB_1RC---_1LD1LG_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5324_21 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LE_1LB0RC_0RB0LF_1RB1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0RE_1RB0LC_0LB0RF_1LB1RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5324_22 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RB_1LE0RC_0RC0LF_1LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LB_1RE0LC_0LC0RF_1RE0RG_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_23 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RF_1LE---_1LB0LB_1LF0RG_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LF_1RE---_1RB0RB_1RF0LG_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5324_24 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_0RF0RB_1LG1LC_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
