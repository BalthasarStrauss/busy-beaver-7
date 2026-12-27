(* CTL7D_5580.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5580) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_00 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RB_1LF0LC_0LA---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LB_1RF0RC_0RA---_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1LE1LA_0RF1LC_1LE1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1RE1RA_0LF1RC_1RE1LB_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1LE1LA_0RF1LC_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1RE1RA_0LF1RC_1RE1LB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RE0LF_1RB0RE_1LA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LE0RF_1LB0LE_1RA---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0LD_0RD0LE_1LA1LF_0LA0RC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_---0RD_0LD0RE_1RA1RF_0RA0LC_0LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RB1LD_0RE0LA_0LC0RB_1RE1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LB1RD_0LE0RA_0RC0LB_1LE1LB_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_07 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1LE0LD_0RB0LF_1LA---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1RE0RD_0LB0RF_1RA---_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1LE0LD_0RB0LF_1LA---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1RE0RD_0LB0RF_1RA---_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1LC_0RE1RA_1LE1LF_---1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD1RC_0LE1LA_1RE1RF_---1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD1RG_0LE0RG_0RF---_1LB0RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD1LG_0RE0LG_0LF---_1RB0LA_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_11 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_0RF1LE_0LF1LC_---0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LB_0LF1RE_0RF1RC_---0RG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_12 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1LB0LE_---1LF_0LD1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1RB0RE_---1RF_0RD1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_13 : ~halts (TM_from_str "1RB0RA_0LC---_0LF1LD_1RE0RE_1LC1RD_1LG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_0RF1RD_1LE0LE_1RC1LD_1RG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1RE1LF_1LE0LF_1LG0LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_---0RD_1LE1RF_1RE0RF_1RG0RD_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_0RE1LC_1LB0RA_1LA1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF0RD_0LE1RC_1RB0LA_1RA1RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_0RE1LC_1LB1RE_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF0RD_0LE1RC_1RB1LE_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_17 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LD1RC_1LA0LE_1LF1RD_1LG---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LD_1RD1LC_1RA0RE_1RF1LD_1RG---_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_18 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE1RF_0RA0LG_1RC0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LF_1RE1RD_0RE1LF_0LA0RG_1LC0LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_19 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0LE_1LC1LG_1RA1RC_---1LE_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0RE_1RC1RG_1LA1LC_---1RE_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_20 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0RE_1LB1LF_0LA1RE_---1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0LE_1RB1RF_0RA1LE_---1RG_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_21 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LB1RC_1LE1LD_1LF---_1LG1RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1RB1LC_1RE1RD_1RF---_1RG1LA_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RF_0LF0LG_1LC0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1LF_0RF0RG_1RC0LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE1LF_1RB0LF_0LC1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE1RF_1LB0RF_0RC1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5580_24 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE1LG_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE1RG_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
