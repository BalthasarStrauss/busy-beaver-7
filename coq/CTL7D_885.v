(* CTL7D_885.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 885) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_00 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_01 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_02 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_1RE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_03 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_04 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_05 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC0LA_1RA1LF_---1LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC0RA_1LA1RF_---1RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_06 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC0RA_1RA1LF_---1LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC0LA_1LA1RF_---1RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_07 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC0RC_1RA1LF_---1LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC0LC_1LA1RF_---1RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_08 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC0RG_1RA1LF_---1LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC0LG_1LA1RF_---1RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_09 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LB_1RA1LF_---1LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RB_1LA1RF_---1RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_10 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LE_1RA1LF_---0LG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RE_1LA1RF_---0RG_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_11 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LE_1RA1LF_---0LG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RE_1LA1RF_---0RG_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_12 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LE_1RA1LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RE_1LA1RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_13 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LE_1RA1LF_---1LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RE_1LA1RF_---1RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_14 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_15 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_16 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_17 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_1RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_18 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_1RE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_19 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_20 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA0LF_---1RC_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA0RF_---1LC_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_21 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA1LF_---1LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA1RF_---1RG_1RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_22 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1LG_1RA1LF_---1LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1RG_1LA1RF_---1RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_23 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1RA_1RA1LF_---1LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1LA_1LA1RF_---1RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_885_24 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1RE_1RA1LF_---1LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1LE_1LA1RF_---1RG_1RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
