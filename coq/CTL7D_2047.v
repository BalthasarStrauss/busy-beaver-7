(* CTL7D_2047.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2047) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_00 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD1LC_1LE0RC_---0LF_1LB1LA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LD1RC_1RE0LC_---0RF_1RB1RA_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_01 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RF1RD_1LA1LE_---0LC_0RG1RG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LF1LD_1RA1RE_---0RC_0LG1LG_0RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_02 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RA1LD_1RE1LF_---0RC_0LG1RC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1LA1RD_1LE1RF_---0LC_0RG1LC_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_---1RD_1RG1LE_0LD1LF_1LA0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_---1LD_1LG1RE_0RD1RF_1RA0RA_1LA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2047_04 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LD0RA_0RE1LF_---1RF_1LG0RC_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RD0LA_0LE1RF_---1LF_1RG0LC_1LD1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_05 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RA_0LA0LE_1LG0LF_0LB0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LA_0RA0RE_1RG0RF_0RB0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_06 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RC0LA_1RF0RG_1RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LC0RA_1LF0LG_1LC0LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_07 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LC_1LE0LA_1RF0LG_0LC0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD1RC_1RE0RA_1LF0RG_0RC0LE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_1LA0LD_1LF1RF_1RG1RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_1RA0RD_1RF1LF_1LG1LD_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RB_1LB1RF_0LD1LD_0LA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1LB_1RB1LF_0RD1RD_0RA1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_10 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LA_0RE0RC_1LA1LG_0LE1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0RA_0LE0LC_1RA1RG_0RE1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_11 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD1RF_0RE---_1LE0LA_1RB0LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_0LD1LF_0LE---_1RE0RA_1LB0RA_0LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RF_1RA0LE_1RB0LD_1RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0LF_1LA0RE_1LB0RD_1LA1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD1RE_1LE1RA_1LF0LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD1LE_1RE1LA_1RF0RE_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_14 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1RF1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1LF1RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_15 : ~halts (TM_from_str "1RB0LC_0RC0LB_1RD1RE_1LB1LD_0LD0RF_---1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RB_1LD1LE_1RB1RD_0RD0LF_---1LG_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_16 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LG---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RG---_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_17 : ~halts (TM_from_str "1RB0LC_0RC0RE_1RD1LA_1LC0LF_1RG0RD_1RB1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1LD1RA_1RC0RF_1LG0LD_1LB1LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_18 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1RE1LA_1LC0LF_0LD0RC_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0LG_1LE1RA_1RC0RF_0RD0LC_0RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_19 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_0RE0LB_1LG0RF_0LC1LF_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RG_0LE0RB_1RG0LF_0RC1RF_1LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_20 : ~halts (TM_from_str "1RB0LC_1LA0LA_1RD1LB_1RE0RG_1RB1RF_1RC0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_1LD1RB_1LE0LG_1LB1LF_1LC0LD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_21 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD0LA_1LA1RE_1RF---_1LG1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD0RA_1RA1LE_1LF---_1RG1LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_22 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LE_1RA0RA_1LF---_0LG0RG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RE_1LA0LA_1RF---_0RG0LG_1RB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_23 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_1LE0LA_1RF0LG_1RC0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RB_1RE0RA_1LF0RG_1LC0LB_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2047_24 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0RC_0RC0RF_1RB0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0LC_0LC0LF_1LB0LC_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
