(* CTL7D_5005.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5005) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_00 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LE_1RE0RG_0LF0LG_0LC1LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD0RE_1LE0LG_0RF0RG_0RC1RF_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1RE0RF_1LF1RG_1LC0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1LE0LF_1RF1LG_1RC0RG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_02 : ~halts (TM_from_str "1RB---_0RC1LG_0LD1RE_1LE0RG_1RC0LF_1LG0LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0RD1LE_1RE0LG_1LC0RF_1RG0RB_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_03 : ~halts (TM_from_str "1RB---_0RC1RA_0LD1RA_1LE1LG_1RB0LF_1RC0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD1LA_1RE1RG_1LB0RF_1LC0RD_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_04 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RG_0LE0LD_1RA0LF_1LD0RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LG_0RE0RD_1LA0RF_1RD0LA_0LC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_05 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1RE1RA_1LF0LG_0RD0LE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD1LG_1LE1LA_1RF0RG_0LD0RE_0LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_06 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RF_0LE0RF_1LA0LF_1LG1RB_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LF_0RE0LF_1RA0RF_1RG1LB_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RC_1LE1RA_1RF0LE_1LG0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LC_1RE1LA_1LF0RE_1RG0LD_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_08 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RA_1LE1LG_1RB0LF_1LG0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD1LA_1RE1RG_1LB0RF_1RG0RD_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_09 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RE_1LE1LG_1RB0LF_1LG0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD1LE_1RE1RG_1LB0RF_1RG0RD_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_10 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RE_1LE1LG_1RB0LF_1RC0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD1LE_1RE1RG_1LB0RF_1LC0RD_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_11 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LE0LD_1LF0LC_0RF1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_0RE0RD_1RF0RC_0LF1LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_12 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RB_1LE0LG_1RC1LD_1RA0LD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LB_1RE0RG_1LC1RD_1LA0RD_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_13 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LF_0LE0LD_1RE0LC_0RF1RB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RF_0RE0RD_1LE0RC_0LF1LB_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_14 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RG_1LE1RE_0LF0LD_0RA0LE_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LG_1RE1LE_0RF0RD_0LA0RE_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_15 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RF_1LE0LD_1RC0LG_0RC1RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LF_1RE0RD_1LC0RG_0LC1LA_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_16 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_1LE0LC_0LF0LE_1RG0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_1RE0RC_0RF0RE_1LG0RD_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_17 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_1LE1LG_0LF0LE_1RF0LD_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_1RE1RG_0RF0RE_1LF0RD_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_18 : ~halts (TM_from_str "1RB---_1LB1RC_1LF1RD_1LE0RA_1LF0LF_1RG0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RF1LD_1RE0LA_1RF0RF_1LG0RE_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_19 : ~halts (TM_from_str "1RB---_1LB1RC_1LF1RD_1LE0RA_1LF0LF_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RF1LD_1RE0LA_1RF0RF_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_20 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LC_0RE1RB_0RG1RF_1LB0RD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0RC_0LE1LB_0LG1LF_1RB0LD_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5005_21 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LF0RE_0RF1RD_0LG0RA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_0RF0LE_0LF1LD_0RG0LA_0RF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_22 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_1RE0LG_0LF1RF_1RE0RA_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_1LE0RG_0RF1LF_1LE0LA_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5005_23 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_1RE0LG_0LG1RF_1RE0RA_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_1LE0RG_0RG1LF_1LE0LA_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5005_24 : ~halts (TM_from_str "1RB---_1LC0LE_1RA0LD_1RE1LE_1LF1RG_1LB0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LA0RD_1LE1RE_1RF1LG_1RB0RC_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
