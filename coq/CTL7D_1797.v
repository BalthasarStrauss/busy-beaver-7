(* CTL7D_1797.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1797) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_00 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RD0LB_1RA0LE_---1LF_1RG1LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LD0RB_1LA0RE_---1RF_1LG1RG_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_01 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LB1LG_0RA0RE_1LA0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_1RB1RG_0LA0LE_1RA0LC_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1RC1LC_0RF0LC_1RG---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_1LC1RC_0LF0RC_1LG---_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE1LD_0LC0RG_0RA---_0RD1RC_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE1RD_0RC0LG_0LA---_0LD1LC_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_04 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE1LD_0LC0RG_0RA---_0RD1RE_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE1RD_0RC0LG_0LA---_0LD1LE_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE1LD_0LC0RG_0RA---_0RD1RE_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE1RD_0RC0LG_0LA---_0LD1LE_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_06 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE1LD_0LC0RG_0RA---_0RD1RE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE1RD_0RC0LG_0LA---_0LD1LE_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_07 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RG1RD_---1RE_0RF1RC_1LF0LB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LG1LD_---1LE_0LF1LC_1RF0RB_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RG1RD_---1RE_0RF1RC_1LF0LB_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LG1LD_---1LE_0LF1LC_1RF0RB_1LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_09 : ~halts (TM_from_str "1RB1RF_1LC0LB_---0LD_1RE1LG_0RA1RF_0RG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_---0RD_1LE1RG_0LA1LF_0LG1LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_10 : ~halts (TM_from_str "1RB1RF_1LC0LB_---0LD_1RE1LG_0RA1RG_0RG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_---0RD_1LE1RG_0LA1LG_0LG1LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_11 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_0RE0LB_1RA1RF_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1RC_0LE0RB_1LA1LF_1LG0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_12 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_0RE0LB_1RA1RF_1RG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1RC_0LE0RB_1LA1LF_1LG0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_13 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_0RE0LF_1RA1RF_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1RC_0LE0RF_1LA1LF_1LG0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_0RE1LA_1RA1RF_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1RC_0LE1RA_1LA1LF_1LG0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_15 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1LC_0RE1LE_1RA1RF_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1RC_0LE1RE_1LA1LF_1LG0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_16 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LE0LD_1LB0RB_1RF---_1RG0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0RE0RD_1RB0LB_1LF---_1LG0RD_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_17 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0LD_1LE1RG_0LC0LA_0RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0RD_1RE1LG_0RC0RA_0LC1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_18 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_1LA0RE_1LD1RA_0RE1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_1RA0LE_1RD1LA_0LE1LG_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_19 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_1LA0RE_1LD1RA_0RE1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_1RA0LE_1RD1LA_0LE1LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_20 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RD0LC_1LA1RE_1LD1RF_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LD0RC_1RA1LE_1RD1LF_0LG---_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_21 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RD0LC_1LE1RD_1RB1RA_0RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LD0RC_1RE1LD_1LB1LA_0LG---_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_22 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RD1LD_1RB1RE_1RF0LC_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LD1RD_1LB1LE_1LF0RC_0LG---_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_23 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LD1LA_1RE0LE_0RA1RC_0RD0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RD1RA_1LE0RE_0LA1LC_0LD0LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1797_24 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE0LD_0LB0RE_0RA1LG_0RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE0RD_0RB0LE_0LA1RG_0LA1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
