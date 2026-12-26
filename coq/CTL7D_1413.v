(* CTL7D_1413.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1413) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_00 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD0LB_1RA1RE_1RC---_0RD0LC_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1LD0RB_1LA1LE_1LC---_0LD0RC_1RC0LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_01 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RF1LD_0LE1LC_1RA0LA_1LB0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LF1RD_0RE1RC_1LA0RA_1RB0LB_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD1LC_1RE0LA_0RF0RG_---1RA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD1RC_1LE0RA_0LF0LG_---1LA_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA1LD_1RE0LC_1RF0RF_0LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA1RD_1LE0RC_1LF0LF_0RA1LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1413_04 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RE_0RF1LB_0LG1RD_0LA0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LE_0LF1RB_0RG1LD_0RA0LF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_05 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RD_0RE1LB_1LF0LB_0LA0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD0LD_0LE1RB_1RF0RB_0RA0LE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_07 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD0RB_0LE0RC_1LF1LB_1RA1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD0LB_0RE0LC_1RF1RB_1LA1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LC_1RF1RE_---1LC_1RA0RD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RC_1LF1LE_---1RC_1LA0LD_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1413_09 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0RB_1LE1LD_0LA0LC_0LA1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0RD0LB_1RE1RD_0RA0RC_0RA1RC_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_10 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LC1RD_---0RE_1RF0RG_1LB0LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RC1LD_---0LE_1LF0LG_1RB0RE_0RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_11 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0LA_0LF1LE_1RB0RF_0RA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0RA_0RF1RE_1LB0LF_0LA0RC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_12 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---0RA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---0LA_0RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_13 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LC1RD_1LE1RA_---1LF_1LA0LB_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RC1LD_1RE1LA_---1RF_1RA0RB_0RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_14 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD1LA_1LE1RB_1LF0LF_1LC0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0LD1RA_1RE1LB_1RF0RF_1RC0RB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_15 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD0LE_1LA1LC_1LB0RA_0RE0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD0RE_1RA1RC_1RB0LA_0LE0RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_16 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD1RA_0RA1LE_---1LF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD1LA_0LA1RE_---1RF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1413_17 : ~halts (TM_from_str "1RB1RA_0LC1RD_---1LD_1LE0LF_1RA0RA_1LG1RB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_---1RD_1RE0RF_1LA0LA_1RG1LB_0RD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_18 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD0RG_1LE1LA_0RD1LF_0LB1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD0LG_1RE1RA_0LD1RF_0RB1RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_19 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD---_0RE1LB_1LA1RA_0LB1LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD---_0LE1RB_1RA1LA_0RB1RG_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1413_20 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1RE0RC_1LF0LA_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD0RE_1LE0LC_1RF0RA_1RD0RF_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_21 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LE_1LF0LB_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1RE1RE_1RF0RB_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LC_1RE0LG_0RD1RF_1RA---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RC_1LE0RG_0LD1LF_1LA---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LG_1RA0LF_---0LB_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RG_1LA0RF_---0RB_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1413_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LD_1LF0LG_0LC---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RD_1RF0RG_0RC---_0RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
