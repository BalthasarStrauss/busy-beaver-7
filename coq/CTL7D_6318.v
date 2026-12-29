(* CTL7D_6318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_00 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_1LE0LB_---1LF_1RA0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_1RE0RB_---1RF_1LA0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_0RD1LG_0RE0RC_1LF0RG_0LF1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0LD1RG_0LE0LC_1RF0LG_0RF1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_02 : ~halts (TM_from_str "1RB1LC_0RC1LA_0RD0RG_0RE1LA_1LF---_0LF1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_0LD0LG_0LE1RA_1RF---_0RF1LA_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LF_---1LB_0RF1RE_0LG1RA_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RF_---1RB_0LF1LE_0RG1LA_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_04 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RC_1LE1LA_0RF0RE_1LG0RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LC_1RE1RA_0LF0LE_1RG0LB_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_05 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE0RG_0RF0LF_0RB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RB_1RE0LG_0LF0RF_0LB0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_06 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RG0RA_0LE---_1LF1LA_1LG1LF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LG0LA_0RE---_1RF1RA_1RG1RF_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_07 : ~halts (TM_from_str "1RB1LE_0LC1RF_---0RD_1RE0LF_1LB0RG_0LA1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_---0LD_1LE0RF_1RB0LG_0RA1RF_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_08 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1RE0LF_1RG0RB_0RE1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1LE0RF_1LG0LB_0LE1LB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RE_0LD1RA_0RF0RE_0RC0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LE_0RD1LA_0LF0LE_0LC0RG_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_10 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD1RB_1RB1LD_0RF0LD_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD1LB_1LB1RD_0LF0RD_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RE1RF_---0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC1RE_1LE1LF_---0RG_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_12 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1LF_1LA0RA_1LE1RA_0LG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1RF_1RA0LA_1RE1LA_0RG0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_13 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LF1LD_1LE0LD_0RA0LB_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RF1RD_1RE0RD_0LA0RB_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_14 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_---0RG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LA0RD_0LD1RE_1RB0RC_---0LG_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_15 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_0LB0LF_1RB0RF_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_0RB0RF_1LB0LF_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_16 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_1LE1RE_1LF---_1LG0LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_1RE1LE_1RF---_1RG0RA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_17 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF1LB_1LG0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF1RB_1RG0RA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6318_18 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD1LG_1LE1RF_0LE1RF_1RC---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LB_0LD1RG_1RE1LF_0RE1LF_1LC---_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_19 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LG0LD_0LE1RF_1RA0RF_0RA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RG0RD_0RE1LF_1LA0LF_0LA---_0RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_20 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LA---_0RE0RD_1RF0LF_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RD_1RA---_0LE0LD_1LF0RF_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_21 : ~halts (TM_from_str "1RB1RC_1LC1RD_1RA1LD_1RE0LF_---0LA_1RG0LG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1LA1RD_1LE0RF_---0RA_1LG0RG_0LG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_22 : ~halts (TM_from_str "1RB1RD_0LC1RC_1LB1LA_---1RE_1LF1RG_1LC0RF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_1RB1RA_---1LE_1RF1LG_1RC0LF_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_23 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA---_1LD0RE_0RG1LF_0LF1RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_0RA---_1RD0LE_0LG1RF_0RF1LA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6318_24 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0LF0LA_0RC1LE_1LG0RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0RF0RA_0LC1RE_1RG0LA_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
