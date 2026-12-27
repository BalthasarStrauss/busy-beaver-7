(* CTL7D_3097.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3097) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_00 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LA_1RE1RA_1LF0RC_1LG0LF_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0RA_1LE1LA_1RF0LC_1RG0RF_0LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LF0LB_0LG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD0LA_0RE---_1RF0RB_0RG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_02 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD1RA_0LE1LB_1RG0LF_0LD1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_1RD1LA_0RE1RB_1LG0RF_0RD1RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3097_03 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RE_1LE0LC_1RA1LD_0RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD0LE_1RE0RC_1LA1RD_0LG1LA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_04 : ~halts (TM_from_str "1RB1RD_1LC---_0LC0RD_1LE1RC_1RA0LF_0LA1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC0LD_1RE1LC_1LA0RF_0RA1RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_05 : ~halts (TM_from_str "1RB1RD_1LC---_0RF0LD_1LE0LE_1RC0LC_0RG1RA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LF0RD_1RE0RE_1LC0RC_0LG1LA_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_06 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LD1LB_0RE0LC_1RA1RF_1RG0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RD1RB_0LE0RC_1LA1LF_1LG0LE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_07 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LB_0RF0RE_0RG1LC_1LB0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RB_0LF0LE_0LG1RC_1RB0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LE0LD_0LB1RF_1RA0RG_0RD0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RE0RD_0RB1LF_1LA0LG_0LD0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3097_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_1LE0LC_0RA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_1RE0RC_0LA0RB_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_---0LD_1LE0LB_1LF1LF_1LG0LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_---0RD_1RE0RB_1RF1RF_1RG0RE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_11 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_1RF1RA_---1LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_1LF1LA_---1RG_1RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_12 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RA1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LA1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_13 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RF1RA_1LB0LG_0RA0LB_---0RC_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LF1LA_1RB0RG_0LA0RB_---0LC_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RF1LD_1LA1LE_---0LC_1LG0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1LF1RD_1RA1RE_---0RC_1RG0LB_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_15 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3097_16 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_1LF0LE_---0LC_0LA0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD1LB_1RF0RE_---0RC_0RA0RG_0RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_17 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD---_0LF1RE_1RG0LA_0LE1LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD---_0RF1LE_1LG0RA_0RE1RF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3097_18 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD1LA_0RF0LE_0RF0LC_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD1RA_0LF0RE_0LF0RC_1LA1LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_19 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD1LC_0LE0LF_1LA0RG_1LE1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0LD1RC_0RE0RF_1RA0LG_1RE1RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_20 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0LG_0LF1LE_---0RA_1LG1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RA0RG_0RF1RE_---0LA_1RG1RF_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3097_21 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RA_1RF0LE_1LA1LE_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD0LA_1LF0RE_1RA1RE_---0RG_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_22 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD1RF_1RE1LD_1RA0LE_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD1LF_1LE1RD_1LA0RE_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_23 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RA1LD_1LA0LF_1LB1RC_0RE0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RE_0LA1RD_1RA0RF_1RB1LC_0LE0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3097_24 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RD1LD_1RA0LD_1RF0RC_1RC1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0LD1RD_1LA0RD_1LF0LC_1LC1RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
