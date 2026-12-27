(* CTL7D_5381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_00 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RD_1LA1RF_0LD1LF_1LG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LD_1RA1LF_0RD1RF_1RG0LD_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD1LA_1LD1RA_---1LF_0RB1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0LD1RA_1RD1LA_---1RF_0LB1RG_0RA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RD_1LA1RE_1LF0LG_---1LA_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LD_1RA1LE_1RF0RG_---1RA_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LA1LA_1LF1RD_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RA1RA_1RF1LD_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0LA_1LC0LF_1LB0RB_0LG---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0RA_1RC0RF_1RB0LB_0RG---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_05 : ~halts (TM_from_str "1RB1LE_1LC0LD_---0LD_0LE1LD_1RF0RG_1RA1RF_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_---0RD_0RE1RD_1LF0LG_1LA1LF_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_---1LD_1LE0RA_1LF0LG_1LA0LD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_---1RD_1RE0LA_1RF0RG_1RA0RD_1LA1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_07 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1LD_0LA0RC_1RE0LF_0LG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1RD_0RA0LC_1LE0RF_0RG0LB_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_08 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0LG_1LB0RC_1LB1LF_---0LD_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD0RG_1RB0LC_1RB1RF_---0RD_0LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LA_1LD1LA_0RE1LC_0RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RA_1RD1RA_0LE1RC_0LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_---1LD_1LA0LG_1LF1RB_0RG1LB_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---1RD_1RA0RG_1RF1LB_0LG1RB_1LF1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_11 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD1RE_1LB0LF_1RE0RA_1LG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD1LE_1RB0RF_1LE0LA_1RG1LF_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1LA_1LD1RE_0LA1LF_---1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1RA_1RD1LE_0RA1RF_---1RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RD_1RE1RF_1LD---_1LG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0LD_1LE1LF_1RD---_1RG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_14 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA0RE_1RF1RC_1LG1LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA0LE_1LF1LC_1RG1RF_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_15 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA0RE_1RF1RC_1RG1LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA0LE_1LF1LC_1LG1RF_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_16 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RG0LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_17 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LF1LA_1LA1RE_1LC0RG_1RA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RF1RA_1RA1LE_1RC0LG_1LA1RC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_18 : ~halts (TM_from_str "1RB1LG_0LC0LD_1RF1LA_---1RE_0RC0LB_1RA1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_1LF1RA_---1LE_0LC0RB_1LA1LD_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_19 : ~halts (TM_from_str "1RB1LG_0LC0RA_---1LD_0LE1RG_1LA0LF_0RG1LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_---1RD_0RE1LG_1RA0RF_0LG1RB_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_20 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE1RA_1LA1LG_0RD1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE1LA_1RA1RG_0LD1LD_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5381_21 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1RF_1LE0RF_---1LB_1LA1RD_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1LF_1RE0LF_---1RB_1RA1LD_0RF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_22 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD1LA_1LD1LE_0RB1LF_0LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD1RA_1RD1RE_0LB1RF_0RA1RG_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_23 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0RD_1LE1RG_---1RF_1RC1LA_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0LD_1RE1LG_---1LF_1LC1RA_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5381_24 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LA_0LB0RE_1LF0RA_0LB0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RA_0RB0LE_1RF0LA_0RB0RF_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
