(* CTL7D_3876.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3876) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LB0RF_1LB1LD_0LB1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RB0LF_1RB1RD_0RB1RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0LA0LE_1RD1LD_1RB---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0RA0RE_1LD1RD_1LB---_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_03 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD1RA_1RC0LE_1RF0LF_1RC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD1LA_1LC0RE_1LF0RF_1LC1RE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_04 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---0RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---0LA_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3876_05 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RE_0RF0LE_1RA0LF_0LC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1LE_0LF0RE_1LA0RF_0RC1LD_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RG_0RE0LF_---1RC_0RG0LF_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LG_0LE0RF_---1LC_0LG0RF_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_07 : ~halts (TM_from_str "1RB1LA_0LA1LC_1RA0LD_1RE0LE_0RF1LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1LA0RD_1LE0RE_0LF1RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3876_08 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD---_1RE0RF_1LF0LD_1RA1RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD---_1LE0LF_1RF0RD_1LA1LA_0RE0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_09 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_0LE0LF_1LA0LA_0RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_0RE0RF_1RA0RA_0LD0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD1RG_1LA---_0LE1LF_1RC0LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD1LG_1RA---_0RE1RF_1LC0RA_1RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_11 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LC_1RE1RG_0LB0RF_1RC---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RC_1LE1LG_0RB0LF_1LC---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_12 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD0RD_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0RD0LD_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_13 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RG_1LA0LB_---1LF_1LB0LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LG_1RA0RB_---1RF_1RB0RD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_14 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RF_1LA1RB_---0LA_0RE1RG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1LF_1RA1LB_---0RA_0LE1LG_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_15 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF0LG_0LD0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF0RG_0RD0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_16 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_1LB1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_1RB1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_17 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LG_1RC1LF_0LA0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RG_1LC1RF_0RA0RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_18 : ~halts (TM_from_str "1RB1LA_1LB1LC_1RD0LG_1RF0RE_0RG0RC_0LG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1RC_1LD0RG_1LF0LE_0LG0LC_0RG---_0RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_19 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RA1RD_0RB1LE_---0LF_1RD0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LA1LD_0LB1RE_---0RF_1LD0RD_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0LG_1LG1RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0RG_1RG1LG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RD1LE_0LB1LF_0LD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LD1RE_0RB1RF_0RD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LE0LA_0LB0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RE0RA_0RB0RF_0LE0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LD_1LE1LA_1RD1LF_0LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RD_1RE1RA_1LD1RF_0RG0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3876_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA0RE_---1LF_0LG0RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA0LE_---1RF_0RG0LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
