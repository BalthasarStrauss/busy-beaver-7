(* CTL7D_4824.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4824) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_00 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD1LC_1RA0LD_0LE1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD1RC_1LA0RD_0RE1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LA1LD_1LE1RD_1RC0LE_0RE0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RA1RD_1RE1LD_1LC0RE_0LE0LG_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_02 : ~halts (TM_from_str "1RB1LC_0LC1RB_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LB_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_03 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1LF_0RE0RD_1LE0LA_0LG1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD1RF_0LE0LD_1RE0RA_0RG1LE_1LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1LE1LD_0RF0LA_1RB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RA_1RE1RD_0LF0RA_1LB0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_05 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD1RD_1RE0LB_---1RF_1LB1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD1LD_1LE0RB_---1LF_1RB1LG_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_06 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LA_---1RE_1LA1RF_0LA1RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RA0RA_---1LE_1RA1LF_0RA1LG_0LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_07 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LA_0LA1RE_0RF0RC_---1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RA_0RA1LE_0LF0LC_---1LG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_08 : ~halts (TM_from_str "1RB1LC_0RC1RD_1RD1RE_1LE1RB_---0LF_0LA1LG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1LD1LE_1RE1LB_---0RF_0RA1RG_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1RE0LD_1LF0RC_1LA1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RF_1LE0RD_1RF0LC_1RA1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_10 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1RC_1RE1RF_0RC0RA_1LG0RF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD1LC_1LE1LF_0LC0LA_1RG0LF_0RG0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RF1RB_1LC1RD_---1RG_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LF1LB_1RC1LD_---1LG_0LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LA_1RD1LE_1LA1RB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RA_1LD1RE_1RA1LB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LE_1LE---_1RF0LG_0LA0RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RE_1RE---_1LF0RG_0RA0LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_1RE0RG_1LA1RB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_1LE0LG_1RA1LB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE1LB_0RB0LF_---1RG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE1RB_0LB0RF_---1LG_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE1LB_0RB0RF_---1RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE1RB_0LB0LF_---1LG_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LF_0LA0RE_1LA1RD_0RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RF_0RA0LE_1RA1LD_0LD1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0LA1RE_0RG1RF_1RD1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0RA1LE_0LG1LF_1LD1RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_19 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_0RB0RA_0LG0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_0LB0LA_0RG0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_20 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_0RD1LB_1LA0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_0LD1RB_1RA0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_0RE0RF_1LA0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_0LE0LF_1RA0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_22 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1RD1LB_0LG0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1LD1RB_0RG0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_23 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_---0LE_0RF0RG_1LB1RF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_---0RE_0LF0LG_1RB1LF_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4824_24 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB0RE_0LF1RF_0RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB0LE_0RF1LF_0LG1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
