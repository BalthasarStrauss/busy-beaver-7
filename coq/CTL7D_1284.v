(* CTL7D_1284.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1284) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_00 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0RE_1RE---_1RF0LA_1LE0LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0LE_1LE---_1LF0RA_1RE0RG_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_01 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0RF_0RE---_1LF0LG_1RE0LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0LF_0LE---_1RF0RG_1LE0RA_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1284_02 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC0RB_1LE0LD_0LF0RC_1LA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC0LB_1RE0RD_0RF0LC_1RA1LA_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD0LA_1LE0RF_1RA1LF_0RC0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD0RA_1RE0LF_1LA1RF_0LC0RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RG_0RE0LF_---0RF_1RC1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1LG_0LE0RF_---0LF_1LC1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0LD_1LC1RE_1LF1RG_---0LA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0RD_1RC1LE_1RF1LG_---0RA_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_06 : ~halts (TM_from_str "1RB1LG_0RC1RE_0LC1LD_1LA0RB_1LF0RB_---1LD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0RC1RD_1RA0LB_1RF0LB_---1RD_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_07 : ~halts (TM_from_str "1RB1LG_0RC1RE_0LD1RA_1LB---_1RC0LF_0LA1LF_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0RD1LA_1RB---_1LC0RF_0RA1RF_0LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_08 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RC_1LA0LF_1LF1LE_0RA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LC_1RA0RF_1RF1RE_0LA0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_09 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RF_0RE1LA_1LC0LA_---1LD_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LF_0LE1RA_1RC0RA_---1RD_0LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_10 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1LA_1LB0LD_0RA0LF_---0LC_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1RA_1RB0RD_0LA0RF_---0RC_0LD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1284_11 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RF_1LB0LC_0RC0LD_0RE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1LF_1RB0RC_0LC0RD_0LE0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1284_12 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1RB_1LE---_1LG0LF_1LE0RE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1LB_1RE---_1RG0RF_1RE0LE_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1RB_0LE---_1RF0LG_1LA0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1LB_0RE---_1LF0RG_1RA0LC_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_14 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD---_0RE1RA_0RF0LE_1LA1RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD---_0LE1LA_0LF0RE_1RA1LD_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_15 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD---_1LE0LA_0RB0LC_1RD0RF_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD---_1RE0RA_0LB0RC_1LD0LF_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_16 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD---_1LE1RG_0LF0LE_1RF1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD---_1RE1LG_0RF0RE_1LF1RD_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_17 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LA_1LE---_1LF1LC_0RB0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RA_1RE---_1RF1RC_0LB0RG_1RC1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_18 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RB_1LE1LA_0LA0LD_1RG---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LB_1RE1RA_0RA0RD_1LG---_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_19 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_20 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RE_0LE1RE_1LA1LF_1LC0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LE_0RE1LE_1RA1RF_1RC0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_21 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD---_1LE0LE_1LA1LD_1RD0RA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD---_1RE0RE_1RA1RD_1LD0LA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_22 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD1RB_1LE0LD_1RB1LD_1LA1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD1LB_1RE0RD_1LB1RD_1RA1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_23 : ~halts (TM_from_str "1RB1LG_0RC1RG_0RD---_1LD0LE_1RF0LA_1RB0RC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_0LD---_1RD0RE_1LF0RA_1LB0LC_1LF0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1284_24 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD0RA_0LE1RA_1RG1LF_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD0LA_0RE1LA_1LG1RF_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
