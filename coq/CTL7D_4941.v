(* CTL7D_4941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LG1LD_1RA0LC_0RB1LF_---1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RG1RD_1LA0RC_0LB1RF_---1RD_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LG1LD_1RA0LC_0RB1LF_---1LD_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RG1RD_1LA0RC_0LB1RF_---1RD_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RF0RD_1LE1RD_1RG1LB_0RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LF0LD_1RE1LD_1LG1RB_0LA0RC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_1RG0LE_1LF0LE_0LD0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LA_1LG0RE_1RF0RE_0RD0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RG_1RF0LE_1LD0LD_0RG0RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LG_1LF0RE_1RD0RD_0LG0LE_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1LC_1RE0RA_0LF1RC_---1LG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1RC_1LE0LA_0RF1LC_---1RG_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_06 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LC_1RD1LA_0RB0RA_---1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0RC_1LD1RA_0LB0LA_---1RG_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_07 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RB_---1LA_0RC1LE_0LG1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LB_---1RA_0LC1RE_0RG1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_08 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD---_1RE1LF_1LD1RA_0LG0LD_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1LD---_1LE1RF_1RD1LA_0RG0RD_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_09 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RC_0LE0LD_1RF0LG_1RA---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LC_0RE0RD_1LF0RG_1LA---_0LB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RD0RC_1LE1LB_1LF0LE_1RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1LD0LC_1RE1RB_1RF0RE_1LA0RC_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_11 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RD0RC_1LE1LB_1LF0LE_1RA0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1LD0LC_1RE1RB_1RF0RE_1LA0LD_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_12 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RD0RC_1LE1LB_1LF0LE_1RA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1LD0LC_1RE1RB_1RF0RE_1LA0LD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_13 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD0LA_1LE1LB_0RA0LD_0RG---_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD0RA_1RE1RB_0LA0RD_0LG---_0RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_14 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_0LE0RG_0LE0LA_1LE0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_0RE0LG_0RE0RA_1RE0LF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_15 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0RE_1LE0LB_1RA0LD_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD0LE_1RE0RB_1LA0RD_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_16 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_1LE---_1LF0LE_1LG0LB_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD0LA_1RE---_1RF0RE_1RG0RB_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_17 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LB1LB_1LA1RE_1LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_1RB1RB_1RA1LE_1RD0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_18 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1RE1LB_1LA1RE_1LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_1LE1RB_1RA1LE_1RD0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_19 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_0LE0LD_1RF0LG_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0RB_0RE0RD_1LF0RG_1LA---_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_20 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RA1LD_1LE0RA_1LB1RA_---0RE_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LA1RD_1RE0LA_1RB1LA_---0LE_0RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE1LG_1LC0RD_0RB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_1RE1RG_1RC0LD_0LB0RE_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4941_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0RB_1LC0LF_1LF0LE_1RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0RE0LB_1RC0RF_1RF0RE_1LA0LG_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_23 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LE1LB_0RA0RD_1RG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RE0RD_1RE1RB_0LA0LD_1LG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4941_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC1LD_1RB1LB_1RA0RB_0LB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC1RD_1LB1RB_1LA0LB_0RB0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
