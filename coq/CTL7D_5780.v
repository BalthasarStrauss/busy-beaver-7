(* CTL7D_5780.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5780) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_00 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RB_1LA1RC_0LF---_1LF1LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1LD0LB_1RA1LC_0RF---_1RF1RG_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_01 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1RC_1LE0LA_---1LA_0RG0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1LC_1RE0RA_---1RA_0LG0RF_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_02 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0RF_1LE0RD_1LG1LA_---1RD_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0LF_1RE0LD_1RG1RA_---1LD_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_03 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RG1LC_---0RD_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_04 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_0LE0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RG1LC_0RE0RD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_05 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RD0LB_1LA1RE_1RF1RD_---1LA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_0LD0RB_1RA1LE_1LF1LD_---1RA_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_06 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RB0LC_1RA0RE_1LF1RE_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0LB0RC_1LA0LE_1RF1LE_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_07 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LE1LF_0RF0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RE1RF_0LF0RG_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_08 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD0RC_0RE0RG_1LF---_0LF0RB_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD0LC_0LE0LG_1RF---_0RF0LB_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_09 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RF1LD_0LE0LA_1LB0LG_1RB0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_0LF1RD_0RE0RA_1RB0RG_1LB0LC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_10 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LF_1RE1RC_1LA0RB_0RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RF_1LE1LC_1RA0LB_0LC1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_11 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD0RB_1LE0LG_1LC1LF_0LF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD0LB_1RE0RG_1RC1RF_0RF1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_12 : ~halts (TM_from_str "1RB1LC_0RC1RA_0RD0LA_0LE0RA_1LF0LE_0LG---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_0LD0RA_0RE0LA_1RF0RE_0RG---_1RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_13 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_1RF1RE_1LF1LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_1LF1LE_1RF1RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1RF_1RE0RD_---0RB_0LG0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD1LF_1LE0LD_---0LB_0RG0LF_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_1LB0RE_0LG1RF_1RE0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB1RA_1RB0LE_0RG1LF_1LE0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_16 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1RE_0RF0RE_1RG0LF_0RA1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1LE_0LF0LE_1LG0RF_0LA1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_17 : ~halts (TM_from_str "1RB1LC_1LB0LC_1LD0RE_1LA0LG_1RA1RF_0RC1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1RD0LE_1RA0RG_1LA1LF_0LC1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_18 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_0LE0LC_1LF1LD_0RG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_0RE0RC_1RF1RD_0LG1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_19 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1RE_1RE1LD_---0LF_0RB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1LE_1LE1RD_---0RF_0LB1RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_20 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_21 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RG_0LE0LD_1LF0RA_0RE1LD_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LG_0RE0RD_1RF0LA_0LE1RD_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_22 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD1RB_0RE0LA_---1LF_0RB1LB_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RD1LB_0LE0RA_---1RF_0LB1RB_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RB_1RE1LF_1LA0RG_---1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD1LB_1LE1RF_1RA0LG_---1RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5780_24 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_1LE1RD_0LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_1LE0RC_1RE1LD_0RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
