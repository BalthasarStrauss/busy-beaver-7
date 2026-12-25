(* CTL7D_879.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 879) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_879_00 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RB_1LD0RE_0RG1LF_1RE0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LB_1RD0LE_0LG1RF_1LE0RA_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RF_0LD0LA_1RD0LB_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LF_0RD0RA_1LD0RB_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_02 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RF_0LD0LA_1RF0LB_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LF_0RD0RA_1LF0RB_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_03 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RE_1LE0RE_1LF0RG_---0LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LE_1RE0LE_1RF0LG_---0RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1LA1RF_0LA0LB_1RA0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1RA1LF_0RA0RB_1LA0LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_05 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1LE1RB_1LA0LB_1RG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1RE1LB_1RA0RB_1LG---_1LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1RE1RF_0LA0LB_1RA0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1LE1LF_0RA0RB_1LA0LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RG_---0LA_0LD0LF_1LB1LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LG_---0RA_0RD0RF_1RB1RB_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RG_---0LA_0LD0LF_1RA1LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LG_---0RA_0RD0RF_1LA1RB_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_879_09 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0LF_1LA0RB_0LG1LB_---1LC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0RF_1RA0LB_0RG1RB_---1RC_1LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_879_10 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_0RG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_0LG0RB_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_879_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_0RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_0LG1RF_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_879_12 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_1RG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_1LG0RB_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_879_13 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_1RG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_1LG0RB_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_879_14 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_1LG0RB_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_879_15 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RD_1LE0RF_1RF0LA_0RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LD_1RE0LF_1LF0RA_0LG1RF_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_879_16 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RD_1LE0RF_1RF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LD_1RE0LF_1LF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_17 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RA_0LA0LB_---0LF_1RG0LB_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD1LA_0RA0RB_---0RF_1LG0RB_0LG1LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_18 : ~halts (TM_from_str "1RB1LA_1RC1LF_0LD---_1LG1RE_1RF0RB_1RD1LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0RD---_1RG1LE_1LF0LB_1LD1RE_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_879_19 : ~halts (TM_from_str "1RB1LA_1RC1LF_0LD0RE_---1RE_1LF0RG_1RG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0RD0LE_---1LE_1RF0LG_1LG0RA_1LD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_20 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD---_0RE1RE_1LE0RA_1RG0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD---_0LE1LE_1RE0LA_1LG0RB_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_21 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LD0LF_1RE1LD_1LA0RD_---1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1RD0RF_1LE1RD_1RA0LD_---1RG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_22 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD---_1RE1RB_1RF0RD_1LA0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD---_1LE1LB_1LF0LD_1RA0RG_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_23 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LB_1RE0RC_1LA1RF_0LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RB_1LE0LC_1RA1LF_0RG0RB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_879_24 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LB_1RE1RB_1RF0RD_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RB_1LE1LB_1LF0LD_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
