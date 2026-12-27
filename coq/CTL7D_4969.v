(* CTL7D_4969.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4969) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_00 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RF1RD_1LE1RA_0LB1LE_1RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LF1LD_1RE1LA_0RB1RE_1LG---_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4969_01 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RD0RC_1LE1RB_1LF0LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1LD0LC_1RE1LB_1RF0RE_0RG0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_02 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RD1LC_1RG1LE_---0LF_0RB0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_1LD1RC_1LG1RE_---0RF_0LB0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_03 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_04 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RD1LC_1RG1LE_---0LF_1RD0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_1LD1RC_1LG1RE_---0RF_1LD0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4969_05 : ~halts (TM_from_str "1RB0RC_0LC1RG_0RE0LD_1LE---_1LF0RB_1LA0LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_0LE0RD_1RE---_1RF0LB_1RA0RF_0LB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_06 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LA_1LE0RG_1LF1LE_0RA0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RA_1RE0LG_1RF1RE_0LA0RE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_07 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RA_1LE1LG_1LF0LD_1RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RD1LA_1RE1RG_1RF0RD_1LA1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_08 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1RA_0RE1LF_1LC0LA_1LD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1LA_0LE1RF_1RC0RA_1RD0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_09 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD0RD_0LE0LA_1RA1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD0LD_0RE0RA_1LA1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_10 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE---_1RA1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE---_1LA1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_11 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE0LF_0RG1LF_1LE0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE0RF_0LG1RF_1RE0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_12 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE0LF_1RG1LF_1LE0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE0RF_1LG1RF_1RE0LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_13 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE1LE_1RA1LF_1LE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE1RE_1LA1RF_1RE1LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_14 : ~halts (TM_from_str "1RB0RC_1LA---_1LE1RD_1LD1RA_0LF0LE_1RG0LC_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE1LD_1RD1LA_0RF0RE_1LG0RC_1LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_15 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RB1LD_1RA1LE_0LF0LG_---0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_0LB1RD_1LA1RE_0RF0RG_---0RD_1LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_16 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_0RC0RG_0LB1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_0LC0LG_0RB1RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_17 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_1RC1RG_1LB1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_1LC1LG_1RB1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_18 : ~halts (TM_from_str "1RB0RC_1LC0RE_---1LD_1LE1LF_1RA0LE_1LG0RB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_---1RD_1RE1RF_1LA0RE_1RG0LB_1RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_19 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RB0LD_1LA---_1RF0LG_1LG0RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0LB0RD_1RA---_1LF0RG_1RG0LF_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_20 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD1RA_0LD1LE_0LF0RG_1RB1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD1LA_0RD1RE_0RF0LG_1LB1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_21 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RC_1LA0LE_1LA0LD_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LC_1RA0RE_1RA0RD_1LA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4969_22 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RF0LD_0LE0LD_1RC0LA_1LA---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_0LF0RD_0RE0RD_1LC0RA_1RA---_1LB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4969_23 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RF0LD_0LE0LD_1RC0LA_1LG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_0LF0RD_0RE0RD_1LC0RA_1RG---_1LB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4969_24 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RD0LB_---1RE_1RF0RG_1RD0RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LD0RB_---1LE_1LF0LG_1LD0LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
