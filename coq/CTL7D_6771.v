(* CTL7D_6771.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6771) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6771_00 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_---0LF_1LG0RF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_---0RF_1RG0LF_1RC1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6771_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_1LD0LF_0LG---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_1RD0RF_0RG---_1LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_02 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD0RC_1RE1RE_1LF0LC_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD0LC_1LE1LE_1RF0RC_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RE_1LE1LG_0RF1LF_0LD1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LE_1RE1RG_0LF1RF_0RD1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD0RG_1LA0LB_0RF0LC_1LC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD0LG_1RA0RB_0LF0RC_1RC1LF_---0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LG_1RE---_1LF1LE_1LA1RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RG_1LE---_1RF1RE_1RA1LF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LE1LG_1RB1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RE1RG_1LB1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6771_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RF_1LA1RF_1LF1RD_1RC0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LF_1RA1LF_1RF1LD_1LC0RB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LE_1LD1LA_0LF0LF_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RE_1RD1RA_0RF0RF_1LG1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LF_1LD1LA_---0LF_1RG1LF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RF_1RD1RA_---0RF_1LG1RF_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LG_1LD1LA_---0LF_1RG1LF_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RG_1RD1RA_---0RF_1LG1RF_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD1LG_1LD1LA_---0LF_0RG1LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD1RG_1RD1RA_---0RF_0LG1RF_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD1LG_1LD1LA_---0LF_1RG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD1RG_1RD1RA_---0RF_1LG1RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RG_1LA1RD_0LF0LB_0RA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LG_1RA1LD_0RF0RB_0LA1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_14 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1RF_1RA0LA_0RB1LC_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD1LF_1LA0RA_0LB1RC_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_15 : ~halts (TM_from_str "1RB0LE_1LC0LC_0LD0LB_0RE1RG_1RF1RD_1RA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_0RD0RB_0LE1LG_1LF1LD_1LA1RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_16 : ~halts (TM_from_str "1RB0LE_1LC0LC_1LD0LB_0RA1RD_1RE1RF_0RG---_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1RD0RB_0LA1LD_1LE1LF_0LG---_0LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_18 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LE0LD_1LA1LB_1RF1RB_---1RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1RE0RD_1RA1RB_1LF1LB_---1LG_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LB1LD_1RA1RB_0LG1RD_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RB1RD_1LA1LB_0RG1LD_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LC1LD_1RA1RB_0LG1RD_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RC1RD_1LA1LB_0RG1LD_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_21 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1LD_1RA0LF_---1RD_0LC1LB_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1RD_1LA0RF_---1LD_0RC1RB_0LF1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_22 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LD1LC_0RA---_1RF1LG_1RA0RF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RD1RC_0LA---_1LF1RG_1LA0LF_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_23 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0RD_1LE1RC_1LF1LG_1LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0LD_1RE1LC_1RF1RG_1RA1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6771_24 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0RD_1LE1RC_1LF1LG_1LA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0LD_1RE1LC_1RF1RG_1RA1RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
