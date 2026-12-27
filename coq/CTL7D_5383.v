(* CTL7D_5383.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5383) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_00 : ~halts (TM_from_str "1RB1RA_1RC1LF_0LD1RF_1LE1LD_1RF0LG_---0RA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_0RD1LF_1RE1RD_1LF0RG_---0LA_1LG1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LC0RD_1LE---_0LF1LE_1RA1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RC0LD_1RE---_0RF1RE_1LA1RE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_02 : ~halts (TM_from_str "1RB1RB_0LC0RG_0LA1LD_1LE1LC_1RF0LE_1RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LG_0RA1RD_1RE1RC_1LF0RE_1LC1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_03 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE0RG_1LA0LF_0RG1LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE0LG_1RA0RF_0LG1RB_1LA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_04 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_05 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LF0LF_0RG1LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RF0RF_0LG1RB_1LF1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_06 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1RG_1LA0LF_0RG1LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1LG_1RA0RF_0LG1RB_1LA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_07 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LA0LF_0RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RA0RF_0LG1RB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_08 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LF0LF_0RG1LB_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RF0RF_0LG1RB_1LG1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_09 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LF0LG_1RF1LA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RF0RG_1LF1RA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_10 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1RD_0LE0RB_0LF1LG_1RF1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1LD_0RE0LB_0RF1RG_1LF1LD_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1LD_0LE1LG_1LF0LG_1RB---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LF1RD_0RE1RG_1RF0RG_1LB---_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_12 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1RD_0LE1LD_1LF0LG_1RB---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LF1LD_0RE1RD_1RF0RG_1LB---_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LD1RD_1RF1LE_0LF0LB_1RA---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0RD1LD_1LF1RE_0RF0RB_1LA---_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RE1LD_1LC0LG_---1RF_1RA0RE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0LE1RD_1RC0RG_---1LF_1LA0LE_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_15 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD1LC_1RE1LA_1RA1RF_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD1RC_1LE1RA_1LA1LF_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_16 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RE1LD_1LB0LD_1RF0RG_0LB0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_0LE1RD_1RB0RD_1LF0LG_0RB0LF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_17 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RA0LD_1LE1RF_1LC1LE_0RA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_0LA0RD_1RE1LF_1RC1RE_0LA0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_18 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RD_1LE0RG_1RA1LF_0LA0LE_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0RD0LD_1RE0LG_1LA1RF_0RA0RE_1RD1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_19 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LD1RA_0LA1LE_0LB0LF_1LG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LD_1RD1LA_0RA1RE_0RB0RF_1RG1RB_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_20 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RD1RB_1LE1RG_0LF1LE_1RB0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1LD1LB_1RE1LG_0RF1RE_1LB0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_21 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RE0LD_1RE1LG_1LF1RA_---0LB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0LE0RD_1LE1RG_1RF1LA_---0RB_0LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_22 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LB_1RE0RE_1LB---_0RA1RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RB_1LE0LE_1RB---_0LA1LG_1LD1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5383_23 : ~halts (TM_from_str "1RB1RC_1RC0LF_0RD0LF_0RE1RD_1LA0LB_0LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_0LD0RF_0LE1LD_1RA0RB_0RG1RC_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5383_24 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RF_---1LE_0RA0LA_0RG1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LF_---1RE_0LA0RA_0LG1RG_0RC0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
