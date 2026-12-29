(* CTL7D_096.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 96) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_02 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_03 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_04 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_05 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_08 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_09 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_10 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_11 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_12 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_13 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_15 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_16 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_17 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_18 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_19 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_20 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_21 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_22 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
