(* CTL7D_194.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 194) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_1LB1LD_1RG1RF_0RG1RB_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_1RB1RD_1LG1LF_0LG1LB_1RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_194_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LB0LD_1LE0LG_0RF1RC_1RD1RA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RB0RD_1RE0RG_0LF1LC_1LD1LA_1LB1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE1LG_0LG0RF_1LE1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LE1RG_0RG0LF_1RE1LE_0RB0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RD_0RF0LE_0RA1LB_1RC0RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1LD_0LF0RE_0LA1RB_1LC0LG_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1LC1LA_1RF0LC_0LB0RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_1RC1RA_1LF0RC_0RB0LG_0LD0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_1LB0LC_1LF0RG_1RG0LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE1RD_1RB0RC_1RF0LG_1LG0RG_0RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LG0LD_1LE0LA_1RB1RF_0RB0LF_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG0RD_1RE0RA_1LB1LF_0LB0RF_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LG0LD_1RA0LC_1RF0RD_1RB0RE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG0RD_1LA0RC_1LF0LD_1LB0LE_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1RE0LC_0RB0RF_0RD0RD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG1RD_1LE0RC_0LB0LF_0LD0LD_0LG0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1RE0LC_0RB0RF_0RD0RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG1RD_1LE0RC_0LB0LF_0LD0LD_1RD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_194_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_0LC1LD_0RF1RE_1LE1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_0RC1RD_0LF1LE_1RE1LG_0LA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_194_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_0LC1LD_0RF1RE_1LE1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_0RC1RD_0LF1LE_1RE1LG_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_194_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_0LC1LD_0RF1RE_1RG0LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_0RC1RD_0LF1LE_1LG0RE_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_194_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_0LC1LD_0RF1RE_1RG1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_0RC1RD_0LF1LE_1LG1LG_0LA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_194_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_0LC1LD_0RF1RE_1RG1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_0RC1RD_0LF1LE_1LG1LG_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_15 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0RF_1LF1RC_0LG1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0LF_1RF1LC_0RG1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_16 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LC1RF_1RB0RG_0RG0RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_0RC1LF_1LB0LG_0LG0LA_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_17 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RG1RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LG1LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_18 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0LE0LE_1RA0LC_0RG1RD_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF1RD_0RE0RE_1LA0RC_0LG1LD_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_19 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0LE0LE_1RA0LC_1RG1LC_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF1RD_0RE0RE_1LA0RC_1LG1RC_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_20 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LG_0RA0LF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RG_0LA0RF_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF1RG_0RA1RB_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF1LG_0LA1LB_0RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_22 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RG_1RF0LC_0RA0RD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LG_1LF0RC_0LA0LD_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_23 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0RG_0LF0LC_0RA1RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0LG_0RF0RC_0LA1LB_0RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_194_24 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1RE0LC_1RA1RB_0RG1RF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1LE0RC_1LA1LB_0LG1LF_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
