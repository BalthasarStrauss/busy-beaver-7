(* CTL7D_5428.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5428) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_0RD0LF_1LD1LE_0RB1LF_1RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0LD0RF_1RD1RE_0LB1RF_1LA1RG_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5428_01 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LC0LD_1RA1LD_0LG1RF_0RC0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RC0RD_1LA1RD_0RG1LF_0LC0LE_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_02 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_---0RB_1RF0RG_1RB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_---0LB_1LF0LG_1LB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_03 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0LG0RB_1RF0RG_0LC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0RG0LB_1LF0LG_0RC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_04 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RB0LC_1RF0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LB0RC_1LF0LG_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_05 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0LC1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0RC1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_06 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0RC1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0LC1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_07 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RB0RB_1RF0RG_0LC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LB0LB_1LF0LG_0RC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_08 : ~halts (TM_from_str "1RB1LC_1RC1LF_0LA1RD_1LA1RE_0LB1RF_1RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_0RA1LD_1RA1LE_0RB1LF_1LG0LC_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RE_---0RE_1RF0LF_0LG1RA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD0LE_---0LE_1LF0RF_0RG1LA_1LB1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_10 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LD0RC_1LA0LF_0RB1RE_0LG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1RD0LC_1RA0RF_0LB1LE_0RG0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5428_11 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0RC_0LA0LD_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0LC_0RA0RD_1LG0RE_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD1LA_1LD1LE_0RB1LF_0LA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD1RA_1RD1RE_0LB1RF_0RA1RG_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5428_13 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD0RF_1LE0RC_0LA0LD_1RG0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD0LF_1RE0LC_0RA0RD_1LG0RE_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1RF_1LE1LD_1LE0LA_---1RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1LF_1RE1RD_1RE0RA_---1LG_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_15 : ~halts (TM_from_str "1RB1LD_1LB0LC_0LD1LC_1RE0RF_1RA1RE_0RG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_0RD1RC_1LE0LF_1LA1LE_0LG1LD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5428_16 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RE1RA_0LE0LE_1RA0LF_1LD1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0LE1LA_0RE0RE_1LA0RF_1RD1RG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5428_17 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA1LB_0RE1RC_---0LF_1RF0LB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA1RB_0LE1LC_---0RF_1LF0RB_0LD1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_18 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RG_---1LE_1LF0RB_1LG0LA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD1LG_---1RE_1RF0LB_1RG0RA_1RB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5428_19 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA---_1LE1RE_0RF0LE_1RG1RB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA---_1RE1LE_0LF0RE_1LG1LB_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_20 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RE_---1LB_0RF0LF_1RA1LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_0RA0LE_---1RB_0LF0RF_1LA1RG_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RB_1LA0LA_0RF1RD_1LG---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LB_1RA0RA_0LF1LD_1RG---_1RG0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_22 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA0RF_0LC1LE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA0LF_0RC1RE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_23 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_0RE1RC_0LF1LG_1LB0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_0LE1LC_0RF1RG_1RB0RF_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5428_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD1LA_1LE---_1LD1LF_0RB1LG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0LD1RA_1RE---_1RD1RF_0LB1RG_0RA1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
