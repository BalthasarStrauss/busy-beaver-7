(* CTL7D_5530.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5530) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RB1LE_0LD0LF_0RF1LA_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD---_0LB1RE_0RD0RF_0LF1RA_0LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_01 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RG0LD_1RE1LB_1LF---_1LC0RF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LG0RD_1LE1RB_1RF---_1RC0LF_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_02 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LB1RD_1LA---_0RF0LG_1RC1RF_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RB1LD_1RA---_0LF0RG_1LC1LF_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_03 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RC_1LE1RG_0RD0LF_1RG1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1LC_1RE1LG_0LD0RF_1LG1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LF_1LA1RD_1LC1LG_0RG---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0RF_1RA1LD_1RC1RG_0LG---_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD---_0LD1RA_0RF0RE_0RB0LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD---_0RD1LA_0LF0LE_0LB0RG_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_06 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD1LE_0LD1RA_1LG1LF_0RC0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD1RE_0RD1LA_1RG1RF_0LC0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LB1RC_0RF1LA_1LC1LF_0LG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RB1LC_0LF1RA_1RC1RF_0RG0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA0LE_0LF0RG_0LC1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA0RE_0RF0LG_0RC1LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_09 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RA0LD_1LC1LG_1RF0LA_1LB1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_0LA0RD_1RC1RG_1LF0RA_1RB1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_10 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RE0LD_0RE1LG_0RF---_1RB1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1LE0RD_0LE1RG_0LF---_1LB1LF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_11 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD1RC_1LA0LA_0RF0LD_0RC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD1LC_1RA0RA_0LF0RD_0LC1LF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0RE0LA_1LB0LG_1LA0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LB_0LE0RA_1RB0RG_1RA0LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RE_1LA0LB_1LG0LB_1LE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LE_1RA0RB_1RG0RB_1RE0LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_14 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RF_---0LA_1LF0LG_0LA0RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LF_---0RA_1RF0RG_0RA0LB_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_15 : ~halts (TM_from_str "1RB1LF_0LC0LF_---0RD_1RE1RC_1LA1RA_1LG0LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RF_---0LD_1LE1LC_1RA1LA_1RG0RF_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_16 : ~halts (TM_from_str "1RB1LF_0LC1RC_1RE0RD_0RC---_0LA0RG_0LE1LF_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LC_1LE0LD_0LC---_0RA0LG_0RE1RF_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_17 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RD1RC_0RE1RA_1LF0RD_0LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LD1LC_0LE1LA_1RF0LD_0RA1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_18 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LD0RC_1RE0LA_1LB1RC_1LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RD0LC_1LE0RA_1RB1LC_1RC0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA0RF_1LB0LA_0RC0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_20 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LA0LD_1LE0RB_0RF---_1LG0LC_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RA0RD_1RE0LB_0LF---_1RG0RC_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_21 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RC_0LA1LB_0RE0RD_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LC_0RA1RB_0LE0LD_0RG0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_22 : ~halts (TM_from_str "1RB1LF_1RC1RA_0LD0LA_---1LE_0RB0LE_0LA0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_0RD0RA_---1RE_0LB0RE_0RA0RG_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_23 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0RB0LD_1RA1LE_---0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD1LE_0LB0RD_1LA1RE_---0RG_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5530_24 : ~halts (TM_from_str "1RB1LG_0LC1RE_0RC0RD_1LA0LE_0RF0LB_1LD0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_0LC0LD_1RA0RE_0LF0RB_1RD0LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
