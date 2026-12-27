(* CTL7D_4841.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4841) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LF_1LE0RA_1LF0LF_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RF_1RE0LA_1RF0RF_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_01 : ~halts (TM_from_str "1RB---_0LC0LD_1RE0RD_1RC0LG_1RF0RB_1LD1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LE0LD_1LC0RG_1LF0LB_1RD1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_0RE1RD_1RF0RE_1LG0RB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RB_0LE1LD_1LF0LE_1RG0LB_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4841_03 : ~halts (TM_from_str "1RB---_0LC0RA_1RD0LB_0RE1RD_1LE0LF_0RC1LG_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1LD0RB_0LE1LD_1RE0RF_0LC1RG_0RC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_04 : ~halts (TM_from_str "1RB---_0LC0RC_1RG1RD_1LE0LG_1LF1LD_1RC0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LG1LD_1RE0RG_1RF1RD_1LC0RG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_05 : ~halts (TM_from_str "1RB---_0LC0RC_1RG1RD_1LE0LG_1LF1LD_1RC1RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LG1LD_1RE0RG_1RF1RD_1LC1LE_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_06 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LD_1LE1RB_1RB0LC_0RA1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RD_1RE1LB_1LB0RC_0LA1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4841_07 : ~halts (TM_from_str "1RB---_0LC1LD_1RE0LD_0LC0RA_0RF1RE_1LF0LG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1LE0RD_0RC0LA_0LF1LE_1RF0RG_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4841_08 : ~halts (TM_from_str "1RB---_0LC1RA_1RA0RD_1RE0RC_1LF1RB_0LG0LF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_1LA0LD_1LE0LC_1RF1LB_0RG0RF_1LC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_09 : ~halts (TM_from_str "1RB---_0LC1RB_0LD1LC_1RE0LE_0RF1LG_0LG0RC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_0RD1RC_1LE0RE_0LF1RG_0RG0LC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_10 : ~halts (TM_from_str "1RB---_0LC1RB_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_11 : ~halts (TM_from_str "1RB---_0LC1RB_1RD1LC_0RG1LE_---0LF_0RB0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1LD1RC_0LG1RE_---0RF_0LB0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_12 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC0RB_0LF0LE_1RF0RA_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC0LB_0RF0RE_1LF0LA_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_13 : ~halts (TM_from_str "1RB---_0RC---_1RD0LF_0RE0LE_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1LD0RF_0LE0RE_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4841_14 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0LG_0LE0LB_1RF0LF_1RC0RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD0RG_0RE0RB_1LF0RF_1LC0LA_0LF1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_15 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LA_0RE0LG_1LF0RB_1LG0RE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RA_0LE0RG_1RF0LB_1RG0LE_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_16 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LD0LE_0LA1RF_0RF0RC_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RD0RE_0RA1LF_0LF0LC_0RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_17 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LD0LE_0LA1RF_1RF0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RD0RE_0RA1LF_1LF0RG_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_18 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RE_1LB0LF_1RC0LA_1LG1RC_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LE_1RB0RF_1LC0RA_1RG1LC_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_19 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1LE0LB_1LB1RD_1RG1LB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1RE0RB_1RB1LD_1LG1RB_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_20 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LE0RG_1LF0LD_1RD0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RE0LG_1RF0RD_1LD0RE_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_21 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RC_1LE0RF_1RF1LD_1LB0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LC_1RE0LF_1LF1RD_1RB0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4841_22 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LE0LC_0LB0LF_1LG0RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RE0RC_0RB0RF_1RG0LA_1RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_23 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0RD0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0LD0LG_0LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4841_24 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LD0LE_0LA1RA_0LC0RB_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LG_1RD0RE_0RA1LA_0RC0LB_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
