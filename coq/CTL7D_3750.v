(* CTL7D_3750.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3750) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0LF_1LE1RD_0RE0LF_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0RF_1RE1LD_0LE0RF_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_02 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RB_1LE0LE_1LF0LD_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LB_1RE0RE_1RF0RD_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_04 : ~halts (TM_from_str "1RB1LA_0LC0LB_0LD1LC_1RD1LE_1RA1RF_---0RG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_0RD1RC_1LD1RE_1LA1LF_---0LG_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_05 : ~halts (TM_from_str "1RB1LA_0LC0RA_---1LD_1LE1LF_0RD1LF_1RG0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_---1RD_1RE1RF_0LD1RF_1LG0RG_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_06 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_0LE0LG_1RF0RD_1RA1RE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_---1RD_0RE0RG_1LF0LD_1LA1LE_0LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_07 : ~halts (TM_from_str "1RB1LA_0RC0LE_0RD1LE_1LE1RD_1LF1RA_0LA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_0LD1RE_1RE1LD_1RF1LA_0RA1RG_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_08 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LA_1LE0RF_1RC1LF_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RA_1RE0LF_1LC1RF_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_09 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD1RE_1LB0LA_0RC1RF_---1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_0RD1LE_1RB0RA_0LC1LF_---1LG_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_10 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RE_1LC---_1RG0LF_0LA1LF_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LE_1RC---_1LG0RF_0RA1RF_0RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_11 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_1LE1RE_0LA1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_1RE1LE_0RA1RE_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_12 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF0LG_1RE0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF0RG_1LE0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_13 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LG_0LA0LF_1RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RG_0RA0RF_1LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_14 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1LF_1LE0RG_0LD0LA_0LE1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD1RF_1RE0LG_0RD0RA_0RE1LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_15 : ~halts (TM_from_str "1RB1LA_1LB1LC_1RD0LF_0RB0RE_0RF0RC_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1RC_1LD0RF_0LB0LE_0LF0LC_0RA0RG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_16 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD1LB_1RA1RE_1RG0RF_0RC0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD1RB_1LA1LE_1LG0LF_0LC0LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_17 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LF0LD_1RE0RB_0RF1RG_0LA1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0RF0RD_1LE0LB_0LF1LG_0RA1LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE0LG_0LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE0RG_0RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_19 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_20 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RG1LD_0RB0LE_1RA0LF_---1LG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0LG1RD_0LB0RE_1LA0RF_---1RG_1RE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_21 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LG_0LF0RA_1RB1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RG_0RF0LA_1LB1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_22 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RG1LD_1LE1RE_1LA0LC_0RC1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0LG1RD_1RE1LE_1RA0RC_0LC1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_23 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_0RF0LA_0RD0RA_0RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_0LF0RA_0LD0LA_0LG1LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3750_24 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD1RE_---0LE_1RG1LF_1RA0LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RD1LE_---0RE_1LG1RF_1LA0RB_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
