(* CTL7D_2531.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2531) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_00 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LC---_1RA1LB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RC---_1LA1RB_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_01 : ~halts (TM_from_str "1RB0RA_0LC0RD_0LD0LD_1RE1LC_1RA0LF_0LG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LD_0RD0RD_1LE1RC_1LA0RF_0RG1RF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_02 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LA0RD_---1LE_1LE1LF_1RG0LF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1RA0LD_---1RE_1RE1RF_1LG0RF_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LF_1LE0LC_1RF0LD_0LA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1RF_1RE0RC_1LF0RD_0RA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_04 : ~halts (TM_from_str "1RB0RA_1LB0RC_0LC0LD_1LE1RF_1RF0LA_1LC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_0RC0RD_1RE1LF_1LF0RA_1RC0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD1LB_1RA0RE_0LG0LF_0LC---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD1RB_1LA0LE_0RG0RF_0RC---_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB0LD_1RE---_0LF0RA_1LF1LB_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_0LB0RD_1LE---_0RF0LA_1RF1RB_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LD_1LF1LG_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RD_1RF1RG_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_08 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LG0LD_1RA0LE_1LD1LF_0RA0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_0RG0RD_1LA0RE_1RD1RF_0LA0RC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_09 : ~halts (TM_from_str "1RB0RA_1RC1RB_0LD0LG_1RF0LE_---1LF_1LD1RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_0RD0RG_1LF0RE_---1RF_1RD1LA_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_10 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD---_1LE0RG_1RF0LF_1RB0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD---_1RE0LG_1LF0RF_1LB0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_11 : ~halts (TM_from_str "1RB0RB_0LC---_1RD1LD_1RE0LC_0RA1RF_1LC1RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC---_1LD1RD_1LE0RC_0LA1LF_1RC1LG_1LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_12 : ~halts (TM_from_str "1RB0RB_0LC0RD_1LD1LB_1RE1LF_0RA0RE_1LG---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LD_1RD1RB_1LE1RF_0LA0LE_1RG---_1LG0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_13 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1RA_1LE1RG_0LF1LB_1LA0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1LA_1RE1LG_0RF1RB_1RA0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2531_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD1RA_1LE0LD_0RC1LC_0LG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD1LA_1RE0RD_0LC1RC_0RG0RB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_15 : ~halts (TM_from_str "1RB0RB_0RC1LG_0LD0RE_1LE---_1LG0LF_1LD1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_0RD0LE_1RE---_1RG0RF_1RD1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_16 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RF0LD_0LE1LC_1LB0LG_1LD1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LF0RD_0RE1RC_1RB0RG_1RD1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_17 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_0LC0LG_1RA0RC_0LC---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LE0RD_0RC0RG_1LA0LC_0RC---_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2531_18 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_1LE0LC_1RF0RA_---1RG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_1RE0RC_1LF0LA_---1LG_1RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1LE0LF_0RB1RE_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1RE0RF_0LB1LE_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA1LD_0LE0LG_1RE0RB_1LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA1RD_0RE0RG_1LE0LB_1RB1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_21 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RA_1LE0RD_1LB0LF_0LG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0LA_1RE0LD_1RB0RF_0RG1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_22 : ~halts (TM_from_str "1RB0RB_1RC0RE_0LD---_1RG1LB_0LF1LE_1RD0LD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_0RD---_1LG1RB_0RF1RE_1LD0RD_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_23 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_0LE0LD_1LF1LE_0RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_0RE0RD_1RF1RE_0LG---_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2531_24 : ~halts (TM_from_str "1RB0RC_0LA---_1LD0LG_0LE1LD_1RF0LF_1RC1LA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD0RG_0RE1RD_1LF0RF_1LC1RA_0LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
