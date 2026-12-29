(* CTL7D_212.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 212) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1RG_0LA0LB_1RC0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1LG_0RA0RB_1LC0LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_15 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_18 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_19 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_21 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_22 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_23 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_24 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
