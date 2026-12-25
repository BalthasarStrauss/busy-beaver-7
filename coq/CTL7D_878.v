(* CTL7D_878.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 878) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RF0LA_1LD0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LF0RA_1RD0LF_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LD_---1LD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RD_---1RD_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LD_---1LD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RD_---1RD_1RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LD_---1LD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RD_---1RD_1RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LD_---1LD_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RD_---1RD_1RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LE_---1LD_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RE_---1RD_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LD_---1LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RD_---1RC_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1RF1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1LC1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RB0LA_0LE0RF_1RG0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LB0RA_0RE0LF_1LG0RD_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---0LG_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---0LG_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---0RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---0LG_1LB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_878_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RF_0RG1LE_0LA0RD_1LD0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LF_0LG1RE_0RA0LD_1RD0LB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_878_15 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RF_0RG1LE_1RD0LA_1LD0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LF_0LG1RE_1LD0RA_1RD0LB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_16 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD---_1RE1LD_1LF1RG_1LA0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1LD---_1LE1RD_1RF1LG_1RA0RF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_17 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RD_1RE0LA_0RF0RB_1RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1LD0LD_1LE0RA_0LF0LB_1LG1LD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_18 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LC0RD_1LE0RF_0LF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RC0LD_1RE0LF_0RF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_19 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LC0RD_1LE0RF_1LF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RC0LD_1RE0LF_1RF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_878_20 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LC0RD_1LE0RF_1RF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RC0LD_1RE0LF_1LF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_21 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LD1RG_---0LA_1LD0LF_1LB1LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RD1LG_---0RA_1RD0RF_1RB1RB_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_22 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LD1RG_---0LA_1LD0LF_1RA1LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RD1LG_---0RA_1RD0RF_1LA1RB_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_878_23 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LD1RG_1LF1LA_0LE0LD_1RC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RD1LG_1RF1RA_0RE0RD_1LC0LB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_878_24 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RB_1LD0RE_0RG1LF_0LA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LB_1RD0LE_0LG1RF_0RA0LE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
