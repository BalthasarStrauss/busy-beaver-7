(* CTL7D_860.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 860) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC1LG_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1RG_1LA0LF_0LC0LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1LG_1RA0RF_0RC0RG_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1RG_1RA0LF_0LC0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1LG_1LA0RF_0RC0RG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE0RE_1RC0LF_1LA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE0LE_1LC0RF_1RA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0LG_1LA1RB_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0RG_1RA1LB_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0LG_1LA1RF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0RG_1RA1LF_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0LG_1LG0RF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0RG_1RG0LF_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0RD_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0LD_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0RD_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0LD_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0RE0LF_1LA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0LE0RF_1RA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1LF0LG_1LG1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1RF0RG_1RG1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1RD0LF_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1LD0RF_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1RD0LF_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1LD0RF_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1RF0LG_1LG1LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1LF0RG_1RG1RF_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LD0LC_0LE1LD_1RF1RG_1RE---_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RD0RC_0RE1RD_1LF1LG_1LE---_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LD1LC_1LA1RE_1LF0LD_---0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RD1RC_1RA1LE_1RF0RD_---0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LD1LD_1RE0LF_0LA1LF_---1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RD1RD_1LE0RF_0RA1RF_---1RG_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE0RB_0LC0LF_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE0LB_0RC0RF_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG1LD_1LE0LF_0RE1RC_1LA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG1RD_1RE0RF_0LE1LC_1RA0RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA1LD_1LE0LA_0LC0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA1RD_1RE0RA_0RC0RF_1RD0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_860_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LA_0LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RA_0RB0RF_1RD0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
