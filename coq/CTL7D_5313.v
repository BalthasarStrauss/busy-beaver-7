(* CTL7D_5313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_00 : ~halts (TM_from_str "1RB---_1RC0LD_1RD---_1LE0RF_0LB1LD_0LB0RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD---_1RE0LF_0RB1RD_0RB0LG_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5313_01 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RB_1LE0RC_1RG0LF_1LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LB_1RE0LC_1LG0RF_1RE0RG_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_02 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RC_1LE0LF_---1LB_1RG1LF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LC_1RE0RF_---1RB_1LG1RF_1RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_04 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RF_1LE---_1LB0LB_1LF0RG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LF_1RE---_1RB0RB_1RF0LG_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5313_05 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_1RB0LC_0RD0LF_1RD1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LB_1LB0RC_0LD0RF_1LD1RG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_06 : ~halts (TM_from_str "1RB---_1RC0LE_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5313_07 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB0LC_0LB0LD_1RB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LF_1RB0RC_0RB0RD_1LB0LG_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD---_1LE1RD_0LB1LG_0RC1LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD---_1RE1LD_0RB1RG_0LC1RC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LC_1RE---_1LF0RC_0LG1LE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RC_1LE---_1RF0LC_0RG1RE_0RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD---_1LE0RD_1LG0LB_0RC1LC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD---_1RE0LD_1RG0RB_0LC1RC_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_11 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RF0LE_0LE1RB_---0RB_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_0LF0RE_0RE1LB_---0LB_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5313_12 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_1RE0RB_1LC0LD_0LC0LE_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_1LE0LB_1RC0RD_0RC0RE_------") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RF0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LF0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE0RB_0RF1LC_1LG1RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE0LB_0LF1RC_1RG1LB_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_15 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE0RB_0RF1LC_1LG1RD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE0LB_0LF1RC_1RG1LD_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_16 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RB_1LF1LC_0RB1RE_0LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LB_1RF1RC_0LB1LE_0RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_17 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RB_0RB0LE_1LG1LF_0LC---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LB_0LB0RE_1RG1RF_0RC---_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_18 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RB_1RG0LE_1LG1LF_0LC---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LB_1LG0RE_1RG1RF_0RC---_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RB0LE_0LE1RD_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1LB0RE_0RE1LD_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_20 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RG_1RB0LE_1LF1LE_1RG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0RD0LG_1LB0RE_1RF1RE_1LG1RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_21 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RF1LE_1LG0LF_1LB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LF1RE_1RG0RF_1RB0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_22 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE1LD_0LF0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RE1RD_0RF0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_23 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE1LD_0LF0RG_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RE1RD_0RF0LG_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5313_24 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LG_1LE0RD_1RF0LB_0LF1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RG_1RE0LD_1LF0RB_0RF1LD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
