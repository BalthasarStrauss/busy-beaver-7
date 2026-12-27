(* CTL7D_6057.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6057) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_00 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA---_0RB1LE_0LD0LF_0RG1LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA---_0LB1RE_0RD0RF_0LG1RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_01 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0RE1LF_1RA0RD_0LG0LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0LE1RF_1LA0LD_0RG0RF_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD---_1LA0LF_1RB1LD_0RA1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD---_1RA0RF_1LB1RD_0LA1RE_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_03 : ~halts (TM_from_str "1RB1RE_0RC1RA_0LD1LF_1LE1LD_1RG0LF_1LC0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0RD1RF_1RE1RD_1LG0RF_1RC0LC_---0LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_04 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LF1RD_---1RE_1RC1RG_0LG1RB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RF1LD_---1LE_1LC1LG_0RG1LB_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LD0LC_0RE0LA_0RA0RG_1RC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RD0RC_0LE0RA_0LA0LG_1LC1LA_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE1RD_1LB0RD_1LD0LF_1RD1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE1LD_1RB0LD_1RD0RF_1LD1LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LC_0RE0LC_0LG0RF_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RC_0LE0RC_0RG0LF_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_08 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0LC_1RA1LC_1LF0RE_1RG0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0RC_1LA1RC_1RF0LE_1LG0LG_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_09 : ~halts (TM_from_str "1RB1RF_0LC---_1RF1LD_1LE0RA_0RA0LG_1RE0RF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LF1RD_1RE0LA_0LA0RG_1LE0LF_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_10 : ~halts (TM_from_str "1RB1RF_0RC1LB_0LD1RF_1LE1LG_1LF0LD_1RA0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_0RD1LF_1RE1RG_1RF0RD_1LA0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD1LA_1RE0RC_1RA1RD_1LG0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LD1RA_1LE0LC_1LA1LD_1RG0RF_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1RB0RC_0RG0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_1LB0LC_0LG0LF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_0LE0LA_1LC0LE_1RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF0RD_0RE0RA_1RC0RE_1LE0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_1LE0LA_0RE1RC_0LG0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0RD_1RE0RA_0LE1LC_0RG0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_16 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD1LD_1LE0LD_0RF0RG_---0RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD1RD_1RE0RD_0LF0LG_---0LA_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_17 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_0RA1LD_1LG1RA_1RE0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RC_0LA1RD_1RG1LA_1LE0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_18 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LF1LD_0RB0LG_0RA1LB_1RA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0RF1RD_0LB0RG_0LA1RB_1LA0RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_19 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RG1LE_0RC0LF_0LC0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LG1RE_0LC0RF_0RC0RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_20 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RB1LC_1RE0LF_1RA1LA_0RD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1LB1RC_1LE0RF_1LA1RA_0LD1RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_21 : ~halts (TM_from_str "1RB1RG_0RC---_0RD1LA_0LE1RC_1LF0RG_0LA0LF_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD1RA_0RE1LC_1RF0LG_0RA0RF_1RE1LD") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_22 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_0LD1RA_1LE0RF_0RA0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_0RD1LA_1RE0LF_0LA0LG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_23 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RD0LB_1RF0RE_1RE0LF_1RA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LD0RB_1LF0LE_1LE0RF_1LA0LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6057_24 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RB0LD_0LE0LA_0LF0LE_0RC1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LB0RD_0RE0RA_0RF0RE_0LC1LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
