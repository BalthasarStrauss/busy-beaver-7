(* CTL7D_5037.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5037) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_00 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_0RC0LD_0LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_0LC0RD_0RA1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_01 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RF_1RE1RA_0LA1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LF_1LE1LA_0RA1RE_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_02 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1RC_1LE0LG_---1LF_0LA1LD_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1LC_1RE0RG_---1RF_0RA1RD_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD1LE_1LC1RF_1LC0LC_0RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1LD1RE_1RC1LF_1RC0RC_0LG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_04 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1RF0LA_---1RG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1RD1LC_0RD1RE_1LF0RA_---1LG_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1RD0LF_1LG0LD_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1LD0RF_1RG0RD_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LE1RA_0LF0RG_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RE1LA_0RF0LG_1RC0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_0RA1RD_1RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_0LA1LD_1LB0RG_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_0RA1RD_1RB1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_0LA1LD_1LB1RG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_1LB1RD_1RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_1RB1LD_1LB0RG_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_1LF1RD_0LG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_1RF1LD_0RG1RB_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LG_1LB1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RG_1RB1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LG_1LB1RF_1RE---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RG_1RB1LF_1LE---_1LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LG_1LF1RD_---0RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RG_1RF1LD_---0LA_1LB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LG_1LF1RD_---1RB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RG_1RF1LD_---1LB_1LB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE1LF_0RA1RD_1LG0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE1RF_0LA1LD_1RG0LB_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LE_1LF0LG_1RA1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RE_1RF0RG_1LA1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0RG_1LF0LG_1LA1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0LG_1RF0RG_1RA1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LF_---1LD_1LG0LE_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RF_---1RD_1RG0RE_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1RC_1LF0LE_1LG1RD_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1LC_1RF0RE_1RG1LD_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1RC_1LF0LE_1LG1RD_1RB0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1LC_1RF0RE_1RG1LD_1LB0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1RA_1RF0LG_---1LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1LA_1LF0RG_---1RE_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE0LF_0RA0LF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE0RF_0LA0RF_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5037_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG1LD_1LE0LG_0RF0LG_---1RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG1RD_1RE0RG_0LF0RG_---1LA_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5037_24 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RA0LD_0LE1LB_1LF0LF_1RB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LA0RD_0RE1RB_1RF0RF_1LB0LG_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
