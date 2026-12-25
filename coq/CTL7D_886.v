(* CTL7D_886.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 886) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_00 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1RE_1RA1LF_---1LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1LE_1LA1RF_---1RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_01 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC1RF_1RA1LF_---1LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC1LF_1LA1RF_---1RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_02 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_03 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_04 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_05 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_06 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_1RE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_07 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_08 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LD0LE_1RA1LF_---1LG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RD0RE_1LA1RF_---1RG_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_09 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0RE0LF_1RA1LF_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0LE0RF_1LA1RF_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_10 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LD0LE_1LF1LG_1RA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RD0RE_1RF1RG_1LA1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_11 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LD0LE_1LF1LG_1RA1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RD0RE_1RF1RG_1LA1RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_12 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LD0LE_1RA1LG_1RA1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RD0RE_1LA1RG_1LA1RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_13 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LF_0RF0LF_1RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RF_0LF0RF_1LA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_14 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LF_1RB0LF_1RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RF_1LB0RF_1LA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_15 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LF_1RC0LF_1RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RF_1LC0RF_1LA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_16 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_17 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_0LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_18 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_0LG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_19 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_20 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_1RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_21 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_22 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_---0LF_1RA1LD_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_---0RF_1LA1RD_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_23 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LF_0LE1LG_0RF0LD_1RA1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RF_0RE1RG_0LF0RD_1LA1RD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_886_24 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LG_0LE0RG_---0LF_1LG1LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RG_0RE0LG_---0RF_1RG1RD_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
