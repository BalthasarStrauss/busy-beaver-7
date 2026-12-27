(* CTL7D_4349.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4349) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_00 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RD0LC_1LE1RA_1RD1LB_0RG1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LD0RC_1RE1LA_1LD1RB_0LG1RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_01 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LC_1LE---_0LF0RG_0RA0LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RC_1RE---_0RF0LG_0LA0RD_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_02 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RD0LB_1RA0RC_0LF0RE_1LG0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1LD0RB_1LA0LC_0RF0LE_1RG0RA_1RC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LE0LD_1LE0LF_1RA1LD_0LG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RE0RD_1RE0RF_1LA1RD_0RG1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RA1LD_0LC0LF_1RB0RC_0LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LA1RD_0RC0RF_1LB0LC_0RG0RB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA1LD_1RE0LC_---1RB_0RG1RD_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA1RD_1LE0RC_---1LB_0LG1LD_1RD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_06 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RB_1RE---_1LF1RC_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_1LD0LB_1LE---_1RF1LC_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_07 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD1RA_1LE0LD_1LB1LE_0RE1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD1LA_1RE0RD_1RB1RE_0LE1RG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RG_---0LE_1RA1LF_1LG1LC_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0LG_---0RE_1LA1RF_1RG1RC_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4349_09 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD0RB_1LE1RB_1LF0LE_1LG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD0LB_1RE1LB_1RF0RE_1RG0RC_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4349_10 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RB_1LE0LB_1LF0LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD1LB_1RE0RB_1RF0RE_0RG0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4349_11 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RB_1LE1RB_1LF0LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD1LB_1RE1LB_1RF0RE_0RG0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_12 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_---1LE_1LA0LG_0RD1RB_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_---1RE_1RA0RG_0LD1LB_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_13 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_1RC1LE_1LA0LD_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_1LC1RE_1RA0RD_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_14 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RE0LD_1LB0LD_0RA0RG_1LD---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LE0RD_1RB0RD_0LA0LG_1RD---_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_15 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RB1LD_1RA1LE_0LF0LG_---0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_0LB1RD_1LA1RE_0RF0RG_---0RD_1RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_16 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB0LD_1RE1LD_0RC1LF_1LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_0LB0RD_1LE1RD_0LC1RF_1RG0RD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_17 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RE1LD_0RE1LF_0RG1RC_0LG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LE1RD_0LE1RF_0LG1LC_0RG---_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4349_18 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1LB_1RE1RD_1LF0LA_---0LE_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD1RB_1LE1LD_1RF0RA_---0RE_0RE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_19 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD1LC_1RE1LG_---1RF_1RB0LD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD1RC_1LE1RG_---1LF_1LB0RD_1RE1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_20 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_1LE1LA_0LA0LF_1LE0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RD1LA_1RE1RA_0RA0RF_1RE0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_21 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE0LF_0RG1LF_1LE0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE0RF_0LG1RF_1RE0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_22 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_0RE0LF_---0LB_1LD1LG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_0LE0RF_---0RB_1RD1RG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_23 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LE_1RF1LD_0LB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RC0RE_1LF1RD_0RB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4349_24 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LE0LD_0LB0RD_0RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RE0RD_0RB0LD_0LE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
