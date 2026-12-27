(* CTL7D_5080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5080) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_00 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LD1LB_1LE0RF_0RD1RE_1LG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RD1RB_1RE0LF_0LD1LE_1RG1LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5080_01 : ~halts (TM_from_str "1RB1LF_0LC0LD_0LE0RD_1LC1RG_1LF0LE_1RD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RD_0RE0LD_1RC1LG_1RF0RE_1LD0LB_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LG_1RA0LA_0LC0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LB_0LA1RD_1RE0RG_1LA0RA_0RC0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5080_03 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LA_0LE0RB_1RA0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LB_0LD1RA_0RE0LB_1LA0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LG0RD_1LE1RC_1LF0LC_1LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RG0LD_1RE1LC_1RF0RC_1RA0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_05 : ~halts (TM_from_str "1RB1LF_0LC0RF_0RD1LC_1RB1LE_1RF0LA_1RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0LD1RC_1LB1RE_1LF0RA_1LG1LD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_06 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RC1LD_1LE1LC_1RA0LA_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_0LC1RD_1RE1RC_1LA0RA_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_07 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RD1LC_1LE1LD_1RA0LA_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_0LD1RC_1RE1RD_1LA0RA_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_08 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD0RB_1LE1LD_1RA0LA_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD0LB_1RE1RD_1LA0RA_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_09 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1RC_---0LE_0LF0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD1LC_---0RE_0RF0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_10 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_1LE1LC_1RA0LA_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1RD_1RE1RC_1LA0RA_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_11 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RE0LD_1LA0RF_1RD---_1LG0RG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RB_1LE0RD_1RA0LF_1LD---_1RG0LG_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_12 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LG0RD_1LE1RC_1LF0LC_1LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_0RG0LD_1RE1LC_1RF0RC_1RA0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_13 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LA1LB_0RA1RE_1LC0RD_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_1RA1RB_0LA1LE_1RC0LD_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_14 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LD1LC_1RE0LE_1RA0LF_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_0RD1RC_1LE0RE_1LA0RF_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_15 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_0LE0RF_0RA1LA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_0RE0LF_0LA1RA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_16 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_0LE0RF_1RE1LA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_0RE0LF_1LE1RA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_17 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LE_1LC1RG_1LA0LA_0RD0LC_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RE_1RC1LG_1RA0RA_0LD0RC_1LD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_18 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RB_1RE1RA_1LB1RG_0LB1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LB_1LE1LA_1RB1LG_0RB1RB_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5080_19 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_0LB1RB_0LA1LE_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_0RB1LB_0RA1RE_1RB1RG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_20 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RA_1LE---_0RC1LF_1LG0LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LA_1RE---_0LC1RF_1RG0RA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_21 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RA_1LE---_0RC1LF_1RG0LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LA_1RE---_0LC1RF_1LG0RA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_22 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RC_0LE0LA_1LC---_0LG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LC_0RE0RA_1RC---_0RG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_23 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RC_0LE0LA_1LC---_0LG0RA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LC_0RE0RA_1RC---_0RG0LA_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5080_24 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RC_1LE0LA_1RD---_1LA0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LC_1RE0RA_1LD---_1RA0RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
