(* CTL7D_5420.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5420) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_00 : ~halts (TM_from_str "1RB---_0LC0RC_0LD1LB_1RE0LE_0RF0LC_1RG0RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0RD1RB_1LE0RE_0LF0RC_1LG0LA_1RD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5420_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE1RG_1RA0RF_1LC1RF_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RB_1LE1LG_1LA0LF_1RC1LF_0LE0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_02 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RE1LG_1RC0RF_1RA1RC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RG1RD_1LE1RG_1LC0LF_1LA1LC_0LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0LE0RG_0RF1LC_1RB1RD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0RE0LG_0LF1RC_1LB1LD_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1RD1LE_0LF0LD_1RA0LF_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1LD1RE_0RF0RD_1LA0RF_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_05 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LF_1RE1RB_1LC0LG_1LE0LE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RF_1LE1LB_1RC0RG_1RE0RE_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_06 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RC_1LB0LG_1LF1RF_0RG1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LC_1RB0RG_1RF1LF_0LG1RD_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_07 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1LE0LD_0RF0LE_1LC1RA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LE_1RE0RD_0LF0RE_1RC1LA_0LF1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5420_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF0LG_1RD1LA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF0RG_1LD1RA_0RC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5420_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF1LF_1RD1LA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF1RF_1LD1RA_0RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LC_1RE0LG_1RF0RA_1LD1RB_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RC_1LE0RG_1LF0LA_1RD1LB_0LE1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE1LD_1LA0LG_1RB1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE1RD_1RA0RG_1LB1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_12 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0RB_1LE1RC_0LG1LF_0LE1LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LG0LB_1RE1LC_0RG1RF_0RE1RD_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE0RG_1RF0RC_1RD0RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1RE0LG_1LF0LC_1LD0LD_1LA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_14 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1LB_0RE1LC_0RC0RF_1LC1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1RB_0LE1RC_0LC0LF_1RC1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_15 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LB_1LE0RG_0RF0LC_1LE1LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RB_1RE0LG_0LF0RC_1RE1RC_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_16 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_0RE0LB_1LF1RA_1LG1LD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LA_0LE0RB_1RF1LA_1RG1RD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LE_1RA0LF_0RB0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RE_1LA0RF_0LB0RG_1LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_18 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RC0LF_1LA0LB_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LC0RF_1RA0RB_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5420_19 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RB_1LE0RA_0RF0LE_1LA0RC_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LB_1RE0LA_0LF0RE_1RA0LC_0RD1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_20 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RG_0LA1RE_1LF0RD_1RD1LB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0RD1LG_0RA1LE_1RF0LD_1LD1RB_1LF0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5420_21 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RG_1RE1RA_1LF1RE_0LG0LE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LG_1LE1LA_1RF1LE_0RG0RE_0LB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5420_22 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RG_1RE1RA_1LF1RE_1RC0LE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LG_1LE1LA_1RF1LE_1LC0RE_0LB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5420_23 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LC_0RG1LE_0LD0RF_1RG1LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RC_0LG1RE_0RD0LF_1LG1RF_1RA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5420_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_0RB0LC_0LF1LB_1RC0RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_0LB0RC_0RF1RB_1LC0LA_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
