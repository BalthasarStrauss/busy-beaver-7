(* CTL7D_5391.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5391) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD1LB_1LE0RG_---0LC_0LA1LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD1RB_1RE0LG_---0RC_0RA1RC_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_1LE1LC_1LF0LC_1LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_1RE1RC_1RF0RC_1RG0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA0RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RB_0LE0LF_---1LA_1LG0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LB_0RE0RF_---1RA_1RG0LB_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD0RF_1LE---_1LF1LE_0LG0RA_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD0LF_1RE---_1RF1RE_0RG0LA_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_1LA1LD_0RG1RB_0LA1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LF_1RA1RD_0LG1LB_0RA1LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_0RC0LE_0LD0LB_0LF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_0LC0RE_0RD0RB_0RF1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_0RE0LE_1LA0LB_0LF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_0LE0RE_1RA0RB_0RF1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5391_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_1RC0LE_1RG0LF_1LE0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD---_1LC0RE_1LG0RF_1RE0RA_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_0LF0LB_1LD---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_0RF0RB_1RD---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_0LF0LB_1RA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_0RF0RB_1LA---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RE0LE_1LF0LB_1RB---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LE0RE_1RF0RB_1LB---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_12 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD1RD_1RC1LE_1RG1LF_1LD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_1RD1LD_1LC1RE_1LG1RF_1RD0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5391_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1RA_1LA0RG_0RF1LG_1RC---_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1LA_1RA0LG_0LF1RG_1LC---_1RC0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD---_1LE0RF_1RA1RF_0RE0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD---_1RE0LF_1LA1LF_0LE0RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5391_15 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_1RE0LD_0LA0RF_1RG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LF_1LE0RD_0RA0LF_1LG0RB_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LD1LE_1LA1LE_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RD1RE_1RA1RE_---0LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_17 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LE1LE_1LA1LE_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RE1RE_1RA1RE_---0LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LD1RE_1LA1LE_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RD1LE_1RA1RE_---0LG_1RA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5391_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_0RE1LG_0LB1RC_1RE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_0LE1RG_0RB1LC_1LE1LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_20 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF0LD_1RA0LB_1RA1RD_0LG1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RF0RD_1LA0RB_1LA1LD_0RG1RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_0RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_22 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_23 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RA1RD_1LF0RB_0LD1LE_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LA1LD_1RF0LB_0RD1RE_0LC1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5391_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1LD_1RA0RE_---1RF_1RG0LG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RF1RD_1LA0LE_---1LF_1LG0RG_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
