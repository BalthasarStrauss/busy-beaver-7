(* CTL7D_5347.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5347) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_00 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LE0RD_1RC0LB_0RA0LF_0RB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LE_1RE0LD_1LC0RB_0LA0RF_0LB1RG_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_0RD0RG_1LC1LE_1LF0LF_1LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_0LD0LG_1RC1RE_1RF0RF_1RA1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_02 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA0LB_1LB0RE_1RD1RF_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA0RB_1RB0LE_1LD1LF_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_03 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1LB_0RA0LE_0LC1RF_1RE0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1RB_0LA0RE_0RC1LF_1LE0RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_04 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RG_1RF0RA_---1LA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LG_1LF0LA_---1RA_1LE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_05 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RE1LD_0LC0RF_1RD1LB_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LE1RD_0RC0LF_1LD1RB_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_06 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RG0LD_1RE0LE_1LF0RC_---0LC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LG0RD_1LE0RE_1RF0LC_---0RC_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_07 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RA0LB_1RE1LB_---0RF_1LB1RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LA0RB_1LE1RB_---0LF_1RB1LF_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_08 : ~halts (TM_from_str "1RB1RD_1RC0LA_0RD0LE_1LE1RA_1RA0LF_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0LD0RE_1RE1LA_1LA0RF_1RG0RA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_09 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LD0RC_1RA0LE_0LF1LD_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0RD0LC_1LA0RE_0RF1RD_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_1RD---_0LE1RG_0LA0RF_1LD0LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1LD---_0RE1LG_0RA0LF_1RD0RD_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_11 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LB1RF_---0LE_1LB1LE_1LE0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_0RB1LF_---0RE_1RB1RE_1RE0LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_12 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RE_0RA1LC_0LD0LF_0LC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD0LE_0LA1RC_0RD0RF_0RC0LG_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5347_13 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RD1LC_1RA1LB_1RF0RG_0RB---_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RE_0LD1RC_1LA1RB_1LF0LG_0LB---_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_14 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RD1LA_1RA1RF_0LC1LE_---0RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LD1RA_1LA1LF_0RC1RE_---0LG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_15 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LD_1LE---_0RB1LF_1LG0LE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0RD_1RE---_0LB1RF_1RG0RE_0LC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_16 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LD_1LE---_0RB1LF_1LG0RC_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0RD_1RE---_0LB1RF_1RG0LC_0LC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_17 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LB_---1RF_1RG0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RB_---1LF_1LG0RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_18 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5347_19 : ~halts (TM_from_str "1RB1RE_1LC---_1RC1RD_0LG0RE_1LF0RA_0LD1RD_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LC1LD_0RG0LE_1RF0LA_0RD1LD_0RC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_20 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_0RA1RD_1LD0LD_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_0LA1LD_1RD0RD_1LG1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_21 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_0RA1RD_1LD0RA_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_0LA1LD_1RD0LA_1LG1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_22 : ~halts (TM_from_str "1RB1RE_1LC0RF_---1RD_1LF0LA_0LF1LE_1RG1LA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_---1LD_1RF0RA_0RF1RE_1LG1RA_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_23 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1LD_1LE0LB_0RA0LA_1LA---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RF1RD_1RE0RB_0LA0RA_1RA---_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5347_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LB_1RA0LD_1RF0LE_1RD0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD0RB_1LA0RD_1LF0RE_1LD0LE_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
