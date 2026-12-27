(* CTL7D_5452.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5452) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_00 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LB1RD_1LE1RC_0LA1LA_---0LE_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RB1LD_1RE1LC_0RA1RA_---0RE_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_01 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD---_0LE1LE_0RG1RF_1LD0RF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD---_0RE1RE_0LG1LF_1RD0LF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_0LE1LE_0RG1RF_1LD0RF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0RD---_0RE1RE_0LG1LF_1RD0LF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RA1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0LA1LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB1LD_1LA---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LB0RF_1LB1RD_1RA---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0RD_0RE0RD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0LD_0LE0LD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1RB0RD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1LB0LD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_1LF0RC_1LA---_0RB1LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0LD_1RF0LC_1RA---_0LB1RA_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_08 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD1RA_1LE1LF_---0LD_0RA1LA_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1LD1LA_1RE1RF_---0RD_0LA1RA_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RF_1LE1RA_0RD0LE_1LA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1LD0LF_1RE1LA_0LD0RE_1RA1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1LE1RC_1LB1LE_---0RD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LF_1RE1LC_1RB1RE_---0LD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1LC_1RF1LE_---0RC_1RA0LE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD1RC_1LF1RE_---0LC_1LA0RE_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5452_12 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD0RE_1RD1LC_1RB1RF_1LA---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD0LE_1LD1RC_1LB1LF_1RA---_0RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_13 : ~halts (TM_from_str "1RB0RA_0LC---_1LE1RD_1RC1LG_1LG0LF_0RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_1RE1LD_1LC1RG_1RG0RF_0LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_1RE---_1LA0LB_0RB1RD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1RG1RD_1LE---_1RA0RB_0LB1LD_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_0RE0LB_0RF1RE_1LA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_0RD1RC_0LE0RB_0LF1LE_1RA1LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_16 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LA0LD_0LC0LG_1RF---_1RB0RB_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RA0RD_0RC0RG_1LF---_1LB0LB_1RG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0RD_1LE1RD_0LG1LF_0LD0LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---0LD_1RE1LD_0RG1RF_0RD0RE_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_---1RD_1LG0LE_1LD0LF_1RE1LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---1LD_1RG0RE_1RD0RF_1LE1RE_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RA0LD_1LE1LG_1RF0LC_---1LB_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LA0RD_1RE1RG_1LF0RC_---1RB_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE0LF_0RA0LD_---1LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_1RE0RF_0LA0RD_---1RG_0RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_21 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LE_1LF1RB_0LC0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RE_1RF1LB_0RC0RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_22 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RG_1RF---_0RC0RE_1RA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_0LE0LF_1LA0LG_1LD---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RB_0RE0RF_1RA0RG_1RD---_1RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5452_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_1LA0LG_0RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_1RA0RG_0LA0RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
