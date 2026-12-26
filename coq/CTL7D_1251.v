(* CTL7D_1251.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_00 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LA_1RE0RG_0LC---_1LC1LB_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RA_1LE0LG_0RC---_1RC1RB_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_01 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LC_1LE0LC_0RB1LA_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RC_1RE0RC_0LB1RA_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_02 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LC_1LE0LC_0RG1LA_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RC_1RE0RC_0LG1RA_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_03 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LC_1LE0RB_0RB0LF_0LE0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RC_1RE0LB_0LB0RF_0RE0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_04 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LF_1RE0LG_1LA0RA_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RF_1LE0RG_1RA0LA_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_05 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LG_1LE1RD_0LC1LA_---0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RG_1RE1LD_0RC1RA_---0RE_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_06 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_0RE1LA_0LF---_1LA0LD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_0LE1RA_0RF---_1RA0RD_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_1RE1LA_0LD---_1LA0LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_1LE1RA_0RD---_1RA0RD_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_1RE1LA_0LD---_1LA0LD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_1LE1RA_0RD---_1RA0RD_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_09 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD1RC_1RE0LG_1RF0RG_0LG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD1LC_1LE0RG_1LF0LG_0RG---_1RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_10 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD1RC_1RE0LG_1RF0RG_1RG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD1LC_1LE0RG_1LF0LG_1LG---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_11 : ~halts (TM_from_str "1RB1LG_0LB1LC_0LD0LF_1RD0RE_1LC1RE_---0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_0RD0RF_1LD0LE_1RC1LE_---0RG_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_12 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LA1RD_0RB0RE_1LF0RC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_1RA1LD_0LB0LE_1RF0LC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_13 : ~halts (TM_from_str "1RB1LG_0LB1LC_1RD0LD_1RF1LE_---0LC_1LA0LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_1LD0RD_1LF1RE_---0RC_1RA0RG_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_14 : ~halts (TM_from_str "1RB1LG_0LB1LC_1RD0LD_1RF1LE_---0LC_1LA0LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_1LD0RD_1LF1RE_---0RC_1RA0RG_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_15 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD0RE_1RE0RG_1RF1LA_0LE---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD0LE_1LE0LG_1LF1RA_0RE---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_16 : ~halts (TM_from_str "1RB1LG_0LB1RC_1LD0RD_0RB0LE_1RA1LF_0LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1RD0LD_0LB0RE_1LA1RF_0RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_17 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1LE1RG_1RA0LF_1RC0LE_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1RE1LG_1LA0RF_1LC0RE_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_18 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1RE0LG_1RF0RD_1LD1RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1LE0RG_1LF0LD_1RD1LC_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_19 : ~halts (TM_from_str "1RB1LG_0LC---_1LG0RD_1RE0LG_1RF1RC_0RC0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RG0LD_1LE0RG_1LF1LC_0LC0LB_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_20 : ~halts (TM_from_str "1RB1LG_0LC---_1LG0RD_1RE1LA_1RF1RG_0LD1RD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RG0LD_1LE1RA_1LF1LG_0RD1LD_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_21 : ~halts (TM_from_str "1RB1LG_0LC0LA_0RD1LD_1RE1LB_---1RF_1LC0RC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_0LD1RD_1LE1RB_---1LF_1RC0LC_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_22 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD1LC_0RE0LB_1RF1RE_0RA---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RD1RC_0LE0RB_1LF1LE_0LA---_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_23 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RD1LC_---0RE_1RF1LC_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1LD1RC_---0LE_1LF1RC_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1251_24 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RD1LB_0LE1RF_1LG1RC_1LC0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LD1RB_0RE1LF_1RG1LC_1RC0LD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
