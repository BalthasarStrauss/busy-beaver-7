(* CTL7D_5090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5090) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_00 : ~halts (TM_from_str "1RB1RC_0LC0LG_---0RD_1LE0RG_1LF0LE_1RD0LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RG_---0LD_1RE0LG_1RF0RE_1LD0RF_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_01 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RA0RD_1LE---_0LF0LE_1RC0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RG_1LA0LD_1RE---_0RF0RE_1LC0RG_1RE0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_02 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_0RF0LB_1LB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_0LF0RB_1RB0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_03 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_1RA0LB_1LB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_1LA0RB_1RB0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_04 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_1RA0LB_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_1LA0RB_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_05 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LD1LC_1RA0LD_0LE1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_0RD1RC_1LA0RD_0RE1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_06 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_07 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LE1LE_1LB0LD_1RA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1RD1LF_0RE1RE_1RB0RD_1LA0LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RE_1LE---_1RF0LF_1RA0LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LE_1RE---_1LF0RF_1LA0RE_0RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_09 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RA1LD_1RC0LE_1RF0LD_1RC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_0LA1RD_1LC0RE_1LF0RD_1LC1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_10 : ~halts (TM_from_str "1RB1RC_1LA1RB_0RB1LD_---1LE_1RA0LF_1LG1LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LB_0LB1RD_---1RE_1LA0RF_1RG1RE_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LE0RD_1RC0LC_1RG0LF_1LD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1RE0LD_1LC0RC_1LG0RF_1RD1LF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_12 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RA1LD_1LG0RB_1LF1RB_1LC0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1LA1RD_1RG0LB_1RF1LB_1RC0RF_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_---1LD_1LE0LD_1LA1LE_1RA0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_---1RD_1RE0RD_1RA1RE_1LA0LG_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_14 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_1RE0RD_1LF1RB_1LC0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LA0RD_1LE0LD_1RF1LB_1RC0RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_15 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_1RE0RD_1LF1RB_1LC0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LA0RD_1LE0LD_1RF1LB_1RC0RF_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_16 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RD_1RB0LE_1LF1LG_0LA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LD_1LB0RE_1RF1RG_0RA0RF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_17 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1LE0LC_0LF1LE_1RG1RB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1RE0RC_0RF1RE_1LG1LB_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_18 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1LE0LC_1LF1LE_0RA1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1RE0RC_1RF1RE_0LA1RD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_19 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE0LC_1LF1LE_0RD1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1LE0RC_1RF1RE_0LD1RD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_20 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LG0RD_1LB1LE_0LF1RE_1RD0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1RG0LD_1RB1RE_0RF1LE_1LD0LF_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_21 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RF0RD_1LC1LE_1LB0RD_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LF0LD_1RC1RE_1RB0LD_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_22 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA0LB_1LE0RC_---0LF_1LG0LE_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA0RB_1RE0LC_---0RF_1RG0RE_1LG1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5090_23 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA0LB_1LF0RE_1RA1RC_---0LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA0RB_1RF0LE_1LA1LC_---0RG_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5090_24 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RF0RD_1RC0LE_1LD0LD_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LF0LD_1LC0RE_1RD0RD_1LA0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
