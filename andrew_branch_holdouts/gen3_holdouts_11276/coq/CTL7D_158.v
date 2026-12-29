(* CTL7D_158.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 158) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_0RG0RA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_0LG0LA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_10 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_21 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_22 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_24 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1RG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
