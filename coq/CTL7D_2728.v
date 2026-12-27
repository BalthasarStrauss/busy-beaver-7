(* CTL7D_2728.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2728) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_00 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD0LC_1LE0RA_0LF---_1LG0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0LD0RC_1RE0LA_0RF---_1RG0RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LE0LD_1RF1LC_1LG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0RE0RD_1LF1RC_1RG---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RD_1LE1RD_1RA0LF_0LE0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0LD_1RE1LD_1LA0RF_0RE0RB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2728_03 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RA_1LE---_0LF0LE_1RF0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LA_1RE---_0RF0RE_1LF0LG_0RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_04 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD1RF_0LE0LD_0RA0LF_0RG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LE_1RD1LF_0RE0RD_0LA0RF_0LG0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_05 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC0RD_1LE0LD_1RA0LF_1LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC0LD_1RE0RD_1LA0RF_1RD0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_06 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_0LE1LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_0RE1RD_1LF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_07 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_1RE1LD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_1LE1RD_1LF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_08 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA1LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_09 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0RB0RA_0RF1LB_---1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_0LB0LA_0LF1RB_---1LG_0LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_10 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RA0LD_1LC0LF_1RC1RG_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LA0RD_1RC0RF_1LC1LG_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF1LD_1LA0LC_0RG0LD_1LA---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF1RD_1RA0RC_0LG0RD_1RA---_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_1LA1LE_1LG1LF_1LC0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_1RA1RE_1RG1RF_1RC0RD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE1RB_1RA1LF_0LD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE1LB_1LA1RF_0RD0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2728_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_0RE0LD_0LF1RG_1LB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_0LE0RD_0RF1LG_1RB0RA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LE_0RG1RF_0RC---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RE_0LG1LF_0LC---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_16 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD1LD_1RA0LC_1RF0RC_1LA1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD1RD_1LA0RC_1LF0LC_1RA1RB_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_17 : ~halts (TM_from_str "1RB1RE_1LC1LB_---1LD_1LE1LG_0RA1RF_0LG0LA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---1RD_1RE1RG_0LA1LF_0RG0RA_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_18 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LE0LD_1LC0LD_1LF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RE0RD_1RC0RD_1RF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_19 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RE0LD_1LA0LB_0RF1RE_1RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LE0RD_1RA0RB_0LF1LE_1LG1LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_20 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD0LC_1RE1LC_1LB1RG_0RC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD0RC_1LE1RC_1RB1LG_0LC0LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_21 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1LE1LB_0RF1RF_1LC1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1RE1RB_0LF1LF_1RC1LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_22 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RA0LC_1RG1RF_1LA1RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RC_0LA0RC_1LG1LF_1RA1LG_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_23 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0LB_1RA0LC_0RB0RG_1RG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0RB_1LA0RC_0LB0LG_1LG1RB_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2728_24 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0RG_1LA1LE_0LD0LF_1LC0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0LG_1RA1RE_0RD0RF_1RC0LB_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
