(* CTL7D_6661.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6661) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_1LA0LC_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_1RA0RC_1RF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_01 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RB0RD_1RE0LE_1LD0LA_1RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LB0LD_1LE0RE_1RD0RA_1LG1LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_0RE0LE_1LG1LF_0LE1RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1RD_0LE0RE_1RG1RF_0RE1LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LD_1RA1LG_1RE1LF_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RD_1RE0RD_1LA1RG_1LE1RF_1RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_04 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RB_1LE0LE_1LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LC_1LD1LB_1RE0RE_1RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6661_05 : ~halts (TM_from_str "1RB0RG_0LC1RC_0RF1LD_0RE0LC_1LE0LB_1RA---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_0LF1RD_0LE0RC_1RE0RB_1LA---_0LD0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD---_0LE1RD_1RA0LF_1LE1LF_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_0RD---_0RE1LD_1LA0RF_1RE1RF_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_07 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RF1RD_1LD1LE_1LC0LC_0LE1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_0LF1LD_1RD1RE_1RC0RC_0RE1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_0LE0RE_1LF1LG_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_0RE0LE_1RF1RG_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RA_0LE1LF_0RC1LD_0LD0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1LD1LA_0RE1RF_0LC1RD_0RD0LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_10 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LD_1RA0LC_1RA1RF_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0RD_1LA0RC_1LA1LF_0LE1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_11 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0RA_1LE0RD_1RF0LG_1LE1RC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0LA_1RE0LD_1LF0RG_1RE1LC_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6661_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LE1LD_0LB0LF_1RB1RE_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RE1RD_0RB0RF_1LB1LE_1RG0RA_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RA_1RA0LE_1LF1LC_0LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC1LA_1LA0RE_1RF1RC_0RG---_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE1RG_1RD0LF_1LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE1LG_1LD0RF_1RE0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_15 : ~halts (TM_from_str "1RB1LD_0RC1RD_1RD---_0LE0LF_1RF1RE_0LG0RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1LD---_0RE0RF_1LF1LE_0RG0LA_0LF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_16 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0RD_0LE1RC_0RA1LE_1RB0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0LD_0RE1LC_0LA1RE_1LB0LG_---0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6661_17 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1LD_---0LE_1LF0RG_1RG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA1RD_---0RE_1RF0LG_1LG0RF_1RB0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA1RE_0LC0RA_0RF0RA_---0RG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA1LE_0RC0LA_0LF0LA_---0LG_0RC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6661_19 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LA_1LC---_1RG0LF_0LC1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1RA_1RC---_1LG0RF_0RC1RF_0LA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_20 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_---0LE_0LA0LF_1RE0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_---0RE_0RA0RF_1LE0RC_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_21 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_1LE---_0RG1RB_1LE0LD_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_1RE---_0LG1LB_1RE0RD_1RG1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_22 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RG_1LE0LC_1RD1RB_1LE0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LG_1RE0RC_1LD1LB_1RE0RD_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_23 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC0LD_1LA0LD_1RA0RG_1LE0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC0RD_1RA0RD_1LA0LG_1RE0LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6661_24 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LD_1LA0LD_1RA0RG_1LE0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RD_1RA0RD_1LA0LG_1RE0LC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
