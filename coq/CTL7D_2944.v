(* CTL7D_2944.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2944) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RA_1RE1RG_1LB0LF_0RB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LA_1LE1LG_1RB0RF_0LB0RA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_01 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LD1RG_0LE0LD_0RF0LA_1RF0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1RD1LG_0RE0RD_0LF0RA_1LF0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE0LB_1RA1LA_1RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE0RB_1LA1RA_1LB1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_03 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RF1LD_1LA0LE_---1LC_1RB0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1LF1RD_1RA0RE_---1RC_1LB0LA_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_04 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1RE1RA_0LF1LF_1LG1LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1LE1LA_0RF1RF_1RG1RE_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LA_1LE0LA_1LF0LG_1RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RA_1RE0RA_1RF0RG_1LA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_06 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RB_1LE1RF_1LD0LF_0LA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0LB_1RE1LF_1RD0RF_0RA0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_07 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD1LC_0LE0LA_1LA1RE_1LE---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD1RC_0RE0RA_1RA1LE_1RE---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_08 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_0LE0LC_1LF0LE_1RC1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LF_0RE0RC_1RF0RE_1LC1RA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_09 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RF_0RE1LA_1LC0LA_---1LD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LF_0LE1RA_1RC0RA_---1RD_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_10 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RF0RD_1RE1LA_0LD---_1RD0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_0LF0LD_1LE1RA_0RD---_1LD0LG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_11 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RF0LD_1RE0LC_1RF0RB_1RA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LF0RD_1LE0RC_1LF0LB_1LA0LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_12 : ~halts (TM_from_str "1RB1LG_1LC0LG_1LF0LD_0LE0LC_1RA0RE_1RA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RG_1RF0RD_0RE0RC_1LA0LE_1LA0RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_13 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LC1LD_1RE1LF_0LA0RF_0LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RC1RD_1LE1RF_0RA0LF_0RA0LB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_14 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RD1LB_1RE1LD_---0RF_0LA0RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_0LD1RB_1LE1RD_---0LF_0RA0LA_0RC0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_15 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RB0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LB0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_16 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_1RE0RF_1LF1RB_1RD0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RG_1LE0LF_1RF1LB_1LD0RG_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_17 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RG_1LE0LF_0LD---_1RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1LG_1RE0RF_0RD---_1LA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_18 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1RD_1LA0RF_1RB1LF_0LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1LD_1RA0LF_1LB1RF_0RA1RF_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_19 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0LA_1LB0RE_1RB1LF_0RB1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0RA_1RB0LE_1LB1RF_0LB1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_20 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1LC_1RE1LF_1LC0LF_---1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1RC_1LE1RF_1RC0RF_---1RG_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_21 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_1LE1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_1RE1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_22 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RD_1LE0RE_0LB0LA_---1RC_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LD_1RE0LE_0RB0RA_---1LC_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_23 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RE_---1LE_1LA0LB_1LC1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LE_---1RE_1RA0RB_1RC1LA_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2944_24 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_1LE1LG_1RF0LD_0LA0RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_1RE1RG_1LF0RD_0RA0LE_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
