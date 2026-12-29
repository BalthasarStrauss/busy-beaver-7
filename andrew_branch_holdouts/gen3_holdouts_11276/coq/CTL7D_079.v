(* CTL7D_079.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 79) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_00 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_01 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_02 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_03 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_04 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RA0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RB0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RD0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RF0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LA0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LB0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_15 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_16 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LD0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RE0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LE0LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LF0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RB0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RD0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_22 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LE0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RE0LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1LA0LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1LB0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
