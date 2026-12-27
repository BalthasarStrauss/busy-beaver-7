(* CTL7D_4879.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4879) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4879_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LF1RD_1RB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RF1LD_1LB0RG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LC0RC_0RF0LA_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1RD_0RC0LC_0LF0RA_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1LA1RD_1RB1RF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_1RA1LD_1LB1LF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0RD_0LE1LD_1RD0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0LD_0RE1RD_1LD0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4879_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LA1RD_---0RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RA1LD_---0LG_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4879_05 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LF1RD_---1RB_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RF1LD_---1LB_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_06 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LG0LD_1LA1LD_0RA1RE_1RC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1RG0RD_1RA1RD_0LA1LE_1LC0RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_07 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LG0LD_1LA1LD_0RA1RE_1RC0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1RG0RD_1RA1RD_0LA1LE_1LC0RC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_08 : ~halts (TM_from_str "1RB1LF_1LC1LG_0RB0RD_1RE1LD_---1RF_1LB1RC_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_0LB0LD_1LE1RD_---1LF_1RB1LC_0RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_---1LD_0LE0LA_1RF0LE_0RG0LC_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---1RD_0RE0RA_1LF0RE_0LG0RC_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_10 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LA0RD_1RC0LE_0RC1LG_1RD0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RA0LD_1LC0RE_0LC1RG_1LD0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_11 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LA0RD_1RC0LE_1RD1LG_1RD0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RA0LD_1LC0RE_1LD1RG_1LD0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA1RE_1RC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RD_0LA1LE_1LC0RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_13 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_1LE1RD_1LB1LA_0RB0LG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_1RE1LD_1RB1RA_0LB0RG_1RE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_14 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RE_0LA1LD_1LE0RD_0RG0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0LE_0RA1RD_1RE0LD_0LG0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_15 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD---_1RE1LD_1RG0LF_1RD1LA_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD---_1LE1RD_1LG0RF_1LD1RA_0LA0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_16 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE1RB_0LA1LA_1LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE1LB_0RA1RA_1RA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_17 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RF_1LE0RE_0LA1LA_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LF_1RE0LE_0RA1RA_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1LG0LE_1LF1RF_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1RG0RE_1RF1LF_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_19 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE0RA_1LA0LE_1LD0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE0LA_1RA0RE_1RD0LG_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_20 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RE1LD_0RE0LA_---1RA_1LC1RD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0LE1RD_0LE0RA_---1LA_1RC1LD_0LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_21 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1LB1RC_1RC1LF_1LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1RB1LC_1LC1RF_1RD1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4879_22 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0LE_1RC1RB_1LA0LF_---1LE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0RE_1LC1LB_1RA0RF_---1RE_1LD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_23 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LE_1RE---_0RF1RF_1RC0RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RE_1LE---_0LF1LF_1LC0LB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4879_24 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LC0LD_0RE0LE_1RB0RG_---1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RC0RD_0LE0RE_1LB0LG_---1LE_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
