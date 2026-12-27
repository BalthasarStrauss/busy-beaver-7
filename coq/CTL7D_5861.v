(* CTL7D_5861.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5861) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0LB_1RA0RF_1LC1RF_1RG1RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD0RB_1LA0LF_1RC1LF_1LG1LE_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_01 : ~halts (TM_from_str "1RB---_0LC0RA_0LB1RD_1LC0RE_0RF0RD_1LB0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_0RB1LD_1RC0LE_0LF0LD_1RB0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LB_0LE0RA_1LC---_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RB_0RE0LA_1RC---_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0RA0LD_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0LA0RD_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LG0LD_0LE0RG_1LA1LB_1LD0RE_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RG0RD_0RE0LG_1RA1RB_1RD0LE_1LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_05 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1RG_1LE1RC_0RG0LF_1LE0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD1LG_1RE1LC_0LG0RF_1RE0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_06 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RB_0LE1LA_1LE1LF_0LA1LC_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LB_0RE1RA_1RE1RF_0RA1RC_1RG1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RE_0LD1RA_1LF1LG_1LE1LB_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LE_0RD1LA_1RF1RG_1RE1RB_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_08 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1LE1RD_0LE1LF_1LC0LB_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RG_1RE1LD_0RE1RF_1RC0RB_0LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0LF_0RB0LF_1LG1LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LA_1RE0RF_0LB0RF_1RG1RD_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RD_1LE1RD_1RC1LB_1LG0LE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LD_1RE1LD_1LC1RB_1RG0RE_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LC_1LE0LG_0RB1LF_1LA0LC_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RC_1RE0RG_0LB1RF_1RA0RC_0LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RE_1LE1RD_0RG0LF_1RC0LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LE_1RE1LD_0LG0RF_1LC0RE_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_13 : ~halts (TM_from_str "1RB---_0RC1RB_1RD1RG_1LE1RC_0RG0LF_1LE0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD1LG_1RE1LC_0LG0RF_1RE0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_14 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LD_0LG1LF_0LB0RC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0RD_0RG1RF_0RB0LC_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_15 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RB_0RE0RG_1LF0LC_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LB_0LE0LG_1RF0RC_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_16 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LF_0LE0RD_1RA0LF_0RD0LC_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RF_0RE0LD_1LA0RF_0LD0RC_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_17 : ~halts (TM_from_str "1RB---_1LB1RC_0RE0RD_0RC0LB_1RF1LB_1LG1LA_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LE0LD_0LC0RB_1LF1RB_1RG1RA_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_18 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1RD_0RF1LE_0LB1LD_1RA1RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF1LD_0LF1RE_0RB1RD_1LA1LG_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_19 : ~halts (TM_from_str "1RB---_1LC0RD_0RF1LD_1LE1RF_0LB1LG_1LA0RG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LF1RD_1RE1LF_0RB1RG_1RA0LG_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_20 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB0LF_0RB1LD_1LG0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_1LB0RF_0LB1RD_1RG0RE_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_21 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_0RA1RB_0RF0RB_1RA0LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_0LA1LB_0LF0LB_1LA0RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_22 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1RD_0RB1RC_1LF0RD_1LG1LA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE1LD_0LB1LC_1RF0LD_1RG1RA_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LC1LD_1RE0LG_1RA0RF_0RE0RB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RC1RD_1LE0RG_1LA0LF_0LE0LB_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5861_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0RC_1LE0LD_0LF1LD_1LG1LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0LC_1RE0RD_0RF1RD_1RG1RC_0LB1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
