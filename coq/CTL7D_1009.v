(* CTL7D_1009.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1009) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1RC0LE_1LF0LA_0RC1LD_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1LA_1LC0RE_1RF0RA_0LC1RD_1LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1009_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LE1LD_0RE0LF_1LC0LF_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RE1RD_0LE0RF_1RC0RF_1RA1RG_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LA1LE_1LF0LA_1RB0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RA1RE_1RF0RA_1LB0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_03 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LA1LE_1LF0LA_1RB1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RA1RE_1RF0RA_1LB1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LD1LC_1LE0LG_1LF---_1RG1LA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RD1RC_1RE0RG_1RF---_1LG1RA_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG0RA_1RE0LE_0RB1LF_---0LD_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RG0LA_1LE0RE_0LB1RF_---0RD_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG1RA_---0LE_1RF0LF_0RB1LD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RG1LA_---0RE_1LF0RF_0LB1RD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_07 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RA1RD_0LF1LE_---0LD_1LA0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LA1LD_0RF1RE_---0RD_1RA0LA_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE0LD_1LE0LC_1RE1RF_1RA1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE0RD_1RE0RC_1LE1LF_1LA1RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_0RF0LE_1LB0LA_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE1LA_0LF0RE_1RB0RA_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_10 : ~halts (TM_from_str "1RB1LD_1LC1LA_---0RA_0LE0RB_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_---0LA_0RE0LB_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_11 : ~halts (TM_from_str "1RB1LD_1LC1LA_---0RD_0LE1LD_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_---0LD_0RE1RD_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_12 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RE1LD_0LC1LA_0RF0RG_---1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1LE1RD_0RC1RA_0LF0LG_---1LE_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_13 : ~halts (TM_from_str "1RB1LD_1LC1LB_---1LD_1LE0RF_1RA1RE_1RD0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---1RD_1RE0LF_1LA1LE_1LD0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_14 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RA0LC_0RD1RE_---0RF_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LA0RC_0LD1LE_---0LF_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_15 : ~halts (TM_from_str "1RB1LD_1LC1LB_1LD0LB_0RE1RF_---1RA_0RA1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1RD0RB_0LE1LF_---1LA_0LA1LG_1RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_16 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RA0LB_0RG1RE_0RA1RF_1LC1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LA0RB_0LG1LE_0LA1LF_1RC1LD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_17 : ~halts (TM_from_str "1RB1LD_1LC1LD_---0RA_0LE1LD_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_---0LA_0RE1RD_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_18 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_0LE0RG_1RE0RF_1RA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_0RE0LG_1LE0LF_1LA---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_19 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_0LE0RG_1RE1RF_1LD---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_0RE0LG_1LE1LF_1RD---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_20 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_0LE0RG_1RE1RF_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_0RE0LG_1LE1LF_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_21 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_0RE0LG_1LF---_0RG0RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_0LE0RG_1RF---_0LG0LA_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_22 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_0RE0LG_1RF---_0RG0RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_0LE0RG_1LF---_0LG0LA_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_23 : ~halts (TM_from_str "1RB1LD_1LC1LD_1RB0LB_0LA0RE_1RG1RF_0RD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_1LB0RB_0RA0LE_1LG1LF_0LD---_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1009_24 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RD_1LE0LA_1LF0RG_1RG0LB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LD_1RE0RA_1RF0LG_1LG0RB_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
