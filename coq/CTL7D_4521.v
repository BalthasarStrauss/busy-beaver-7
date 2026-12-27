(* CTL7D_4521.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4521) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LB1RD_1LC0RD_1RF1RD_1RG0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RB1LD_1RC0LD_1LF1LD_1LG0LA_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_01 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LE_1LD0LE_1RA0LG_0RB1LF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RE_1RD0RE_1LA0RG_0LB1RF_0RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LF_1LE0RB_1RB1LD_1LG0LA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RF_1RE0LB_1LB1RD_1RG0RA_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_03 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LE_0LD1RC_1RF0LE_1LG0LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RE_0RD1LC_1LF0RE_1RG0RG_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0RG1LF_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0LG1RF_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RD1RE_1LB0LC_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RC_0LD1LE_1RB0RC_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RD1RE_0LF0LC_1RB0RB_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LD1LE_0RF0RC_1LB0LB_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1RC0RF_0RE1RA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_1LC0LF_0LE1LA_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LC1LD_1LE0LD_1LA---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RC1RD_1RE0RD_1RA---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LF_1RA0RG_0LD1LE_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RF_1LA0LG_0RD1RE_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_10 : ~halts (TM_from_str "1RB---_1LC1LE_0LC1LD_1LA0LD_1RF0LF_1RG0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RC1RD_1RA0RD_1LF0RF_1LG0RF_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_11 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LG0LF_0LF1RE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RG0RF_0RF1LE_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_12 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LD_1LE0RB_0RF0LG_1LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RD_1RE0LB_0LF0RG_1RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_13 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0RD_1LA0LD_0LF0RB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE0LD_1RA0RD_0RF0LB_1RG0LF_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_14 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_1LA0LD_1LG0RF_0RF1RE_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG1RD_1RA0RD_1RG0LF_0LF1LE_0RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_15 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_0LE0LC_1RA1LB_1RB0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_0RE0RC_1LA1RB_1LB0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_16 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_0LE1RE_1LF1RA_0LG0RD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RB_0RE1LE_1RF1LA_0RG0LD_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_17 : ~halts (TM_from_str "1RB---_1LC1RG_0RG1LD_1RE0LE_0LE1LF_1LA0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LG1RD_1LE0RE_0RE1RF_1RA0RF_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_18 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LE_1LD0RE_0LG1LB_0LA0LF_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RE_1RD0LE_0RG1RB_0RA0RF_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_19 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_0RC0RB_0LE1LF_0LA0LF_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_0LC0LB_0RE1RF_0RA0RF_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_20 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LA1LD_1LC---_1LE0RF_1RG1LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_1RA1RD_1RC---_1RE0LF_1LG1RD_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_21 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1RE---_0RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1LE---_0LF1RA_0LF1LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_22 : ~halts (TM_from_str "1RB0LA_1LC0LG_---0LD_1RE0LC_0RE1RF_1LG1RG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_---0RD_1LE0RC_0LE1LF_1RG1LG_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE---_0RE1LF_1RF0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE---_0LE1RF_1LF0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4521_24 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LE1LD_1RE---_0RG0RF_0RF0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RE1RD_1LE---_0LG0LF_0LF0LB_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
