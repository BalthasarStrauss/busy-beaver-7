(* CTL7D_2931.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2931) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LD_0LE1LG_0RF1RA_1RB0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RD_0RE1RG_0LF1LA_1LB0RB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_0LB1LE_---0LF_1RD0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_0RB1RE_---0RF_1LD0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_02 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD1LD_1LE0LC_0LF1LB_1RA---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD1RD_1RE0RC_0RF1RB_1LA---_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_03 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RA_1RE1LF_1LB---_1LB1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LA_1LE1RF_1RB---_1RB1RG_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_04 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RA_1RE1LB_1RB0LF_0LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RB0LA_1LE1RB_1LB0RF_0RG1RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_05 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RG_1LA1LD_0LF0LE_1RF0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LG_1RA1RD_0RF0RE_1LF0LB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_06 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LA0RA_0LE1LF_1LB1LD_0LG0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LD_1RA0LA_0RE1RF_1RB1RD_0RG0LE_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_07 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RC_1LE0LF_1LF0LD_1RG1LE_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LC_1RE0RF_1RF0RD_1LG1RE_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_08 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD---_1RE1RF_1LF0RG_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD---_1LE1LF_1RF0LG_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_09 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD1RA_1LE1LG_1RC0RF_---1RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD1LA_1RE1RG_1LC0LF_---1LG_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_10 : ~halts (TM_from_str "1RB0RC_0LA1RG_1LD1RA_1LE0LB_0RA1RF_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LG_1RD1LA_1RE0RB_0LA1LF_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_11 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_1RE0LD_1LC1RF_1RG0RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RC_1LE0RD_1RC1LF_1LG0LA_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_12 : ~halts (TM_from_str "1RB0RC_0LC1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_13 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RB1LD_1LC0LC_1RG1RF_0RB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LB1RD_1RC0RC_1LG1LF_0LB1LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_14 : ~halts (TM_from_str "1RB0RC_1LA---_0LF1LD_0LE1LD_1RC0LG_1LE1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RF1RD_0RE1RD_1LC0RG_1RE1LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_15 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE0LE_1RC0LG_0LD1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE0RE_1LC0RG_0RD1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_16 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RG_1RD0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LG_1LD0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_17 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_0LC0LA_1RF0LA_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA1RD_0RC0RA_1LF0RA_---1LG_0LC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_18 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LD_0LE0LG_1RE0RF_1LC---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RD_0RE0RG_1LE0LF_1RC---_1LC0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_19 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RF1LD_0LE1LG_1RD1LB_0LF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LF1RD_0RE1RG_1LD1RB_0RF0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_20 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE1RB_1RA0LE_0LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE1LB_1LA0RE_0RG0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD0LC_1LA1LG_---0RF_0RA0LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD0RC_1RA1RG_---0LF_0LA0RF_0LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_22 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LB0LF_1RC0RG_0LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_0RB0RF_1LC0LG_0RA0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_23 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2931_24 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1LA_1RF0LC_1LC1RA_---0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD1RA_1LF0RC_1RC1LA_---0LG_1LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
