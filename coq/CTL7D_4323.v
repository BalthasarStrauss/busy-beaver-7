(* CTL7D_4323.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4323) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_00 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LG1LD_1RE1LC_1RA1LF_---0RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RG1RD_1LE1RC_1LA1RF_---0LD_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LA_1RE0LG_0RB1RE_---0RG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RA_1LE0RG_0LB1LE_---0LG_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RA0RD_1RE0RA_1LA1RG_0LB0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LA0LD_1LE0LA_1RA1LG_0RB0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LB_1LA1RF_0RA0RE_1LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0RD1RB_1RA1LF_0LA0LE_1RC1RG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1RC_---1LA_0RC1LD_1LG1LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RD1LC_---1RA_0LC1RD_1RG1RA_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1RD_1RE0LA_1LA0RD_1LG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RD1LD_1LE0RA_1RA0LD_1RG1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LG_1RE---_1LA1RE_1LE1LF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RG_1LE---_1RA1LE_1RE1RF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RB_1LB0LG_1LC0LA_---0RE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LB_1RB0RG_1RC0RA_---0LE_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_0RE0LG_0LB1RB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_0LE0RG_0RB1LB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4323_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LC_0RE0RE_1LF---_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RC_0LE0LE_1RF---_1LG0RD_1RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4323_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_0LE0LA_1RE1LB_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_0RE0RA_1LE1RB_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1RE1LA_0RA---_0RC0RF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1LE1RA_0LA---_0LC0LF_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_---1RD_1LF1RE_0LF0RC_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---1LD_1RF1LE_0RF0LC_0RA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LE1RD_1LE0RC_1LA0LG_1LD---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RE1LD_1RE0LC_1RA0RG_1RD---_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_15 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LE1RD_1LE0RC_1LA1LG_1LD---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RE1LD_1RE0LC_1RA1RG_1RD---_0RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_16 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LA1LD_0LE0LG_1RE0RB_1LA---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RA1RD_0RE0RG_1LE0LB_1RA---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_17 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LF1LD_1RE0LC_---1RD_1RG1LF_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RF1RD_1LE0RC_---1LD_1LG1RF_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE0RD_1LA1RC_0LA0RG_1LA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE0LD_1RA1LC_0RA0LG_1RA1RF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_19 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA0RD_1RG0LE_0RC1LG_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA0LD_1LG0RE_0LC1RG_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_20 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD0RD_0RE1LB_1RD0LF_0LE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RD0LD_0LE1RB_1LD0RF_0RE1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_21 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD1LD_1RE1RA_1LA1RG_1RA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD1RD_1LE1LA_1RA1LG_1LA1RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_22 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD1LD_1RE1RA_1LC1RG_1RA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD1RD_1LE1LA_1RC1LG_1LA1RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1RG1RE_1LF---_1LA0LA_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1LG1LE_1RF---_1RA0RA_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4323_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE1RG_0LF1LA_0LA1RD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE1LG_0RF1RA_0RA1LD_1LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
