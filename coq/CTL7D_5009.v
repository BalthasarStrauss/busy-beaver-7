(* CTL7D_5009.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5009) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_00 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LF_0RE1RE_1LE0RA_0LC1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0RF_0LE1LE_1RE0LA_0RC1RG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_01 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LC0LD_0RG0LE_1LA1LE_1RA1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RC0RD_0LG0RE_1RA1RE_1LA1LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5009_02 : ~halts (TM_from_str "1RB0LA_1RC0RG_0LD1RF_1LE1RD_0LA0LD_0LB0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0RD1LF_1RE1LD_0RA0RD_0RB0LE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_03 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD1RF_1RE1RD_1LB0LB_---0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD1LF_1LE1LD_1RB0RB_---0LG_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_04 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD1RF_---1LE_1LB0LB_0RC0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD1LF_---1RE_1RB0RB_0LC0LG_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_05 : ~halts (TM_from_str "1RB0LA_1RC1RB_0LD0RG_1RF1LE_1LA1LF_1LE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_0RD0LG_1LF1RE_1RA1RF_1RE0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RA1LD_1LE0LF_0RF1LE_1RF1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LA1RD_1RE0RF_0LF1RE_1LF1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_07 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1LB1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1RB1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_08 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1LE1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1RE1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_09 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LD_1LE1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RD_1RE1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_10 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LD_1RC1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RD_1LC1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_11 : ~halts (TM_from_str "1RB0LB_0LC1LC_1RE0LD_1LC0LC_0RG0RF_0RB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1LE0RD_1RC0RC_0LG0LF_0LB1LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_12 : ~halts (TM_from_str "1RB0LB_0LC1LC_1RE0LD_1LC0LC_1RG0RF_0RB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1LE0RD_1RC0RC_1LG0LF_0LB1LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RC_0LA1LE_1RF1LG_---0RC_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RB_1RD1LC_0RA1RE_1LF1RG_---0LC_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5009_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RG_1LB---_1LF1LE_0LA1LA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD0LG_1RB---_1RF1RE_0RA1RA_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_15 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD1RG_1LE1RB_0LA0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD1LG_1RE1LB_0RA0RF_1RA---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_16 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD1RG_1LE1RB_0LA0LF_1LA---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD1LG_1RE1LB_0RA0RF_1RA---_1RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_17 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1LE_1LB0LC_0RF1LF_0LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1RE_1RB0RC_0LF1RF_0RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_18 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LD1LE_0LF0RG_1RB1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RD1RE_0RF0LG_1LB1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_19 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD1RA_0RE1LF_1LC0LA_1LD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_0RD1LA_0LE1RF_1RC0RA_1RD0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_20 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_0LE0LA_0RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD1LA_0RE0RA_0LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_21 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0LC_1LE0LG_1RA0LD_0RE---_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0RC_1RE0RG_1LA0RD_0LE---_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5009_22 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD0LC_1RE1RF_0RB1RD_---0LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RD0RC_1LE1LF_0LB1LD_---0RA_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5009_23 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_0RE1RF_---1LB_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_0LE1LF_---1RB_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5009_24 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0LC_1RE1RG_0RF1RD_1LC1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0RC_1LE1LG_0LF1LD_1RC1LE_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
