(* CTL7D_4926.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4926) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_00 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1RG1RE_1RF0RB_---0LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1LG1LE_1LF0LB_---0RG_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_01 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LA0LC_---0LE_1RE1LF_1LG1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RA0RC_---0RE_1LE1RF_1RG1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_02 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RA0LD_0LB0RB_0RF1RD_1RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LA0RD_0RB0LB_0LF1LD_1LG---_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4926_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_1RE0LA_1LB1RF_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_1LE0RA_1RB1LF_1LE---_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_04 : ~halts (TM_from_str "1RB1LB_1LC1RB_---1LD_1RE0LF_0RD1LB_0LD1LG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_---1RD_1LE0RF_0LD1RB_0RD1RG_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_05 : ~halts (TM_from_str "1RB1LB_1LC1RB_---1LD_1RE0LF_0RD1RB_0LD1LG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_---1RD_1LE0RF_0LD1LB_0RD1RG_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_06 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RA0LD_1LE0LD_0LB1LF_0RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LA0RD_1RE0RD_0RB1RF_0LG0LC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_07 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD0RE_1RF1LE_1RF1RA_0RG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD0LE_1LF1RE_1LF1LA_0LG1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RC_0LF0RE_1LG0RF_1LF0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LC_0RF0LE_1RG0LF_1RF0RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_09 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0RB_---1LE_1RD1LF_0LG0RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RB_1RD0LB_---1RE_1LD1RF_0RG0LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_10 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_0RF1LE_0LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_0LF1RE_0RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_11 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1LE0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1RE0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1RF_0RD1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1LF_0LD1LF_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD1LE_0LG1RA_1RB0LF_1LE0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD1RE_0RG1LA_1LB0RF_1RE0RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_14 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LC_1RG1LE_1RA0LE_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1RC_1LG1RE_1LA0RE_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_15 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RC0LD_1RG1RE_1RF0RC_0RD1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LC0RD_1LG1LE_1LF0LC_0LD1RD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4926_16 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LE_0RA1RD_0LF0LC_1LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RE_0LA1LD_0RF0RC_1RG0LE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_17 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_18 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_19 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RE1RD_1RC1RF_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LE1LD_1LC1LF_0LG1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_20 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_0RG1RB_1RC1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_0LG1LB_1LC1LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_21 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0RF1LE_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0LF1RE_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4926_22 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0RF1LF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0LF1RF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4926_23 : ~halts (TM_from_str "1RB1LC_0LC0LB_1RE0LD_1LB0RE_1RF0LD_1RG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RB_1LE0RD_1RB0LE_1LF0RD_1LG1LE_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4926_24 : ~halts (TM_from_str "1RB1LC_0LC0LE_---1LD_0LE0RG_1LF0LB_1RG1RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RE_---1RD_0RE0LG_1RF0RB_1LG1LC_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
