(* CTL7D_3641.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3641) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_00 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD1RF_1RA0LE_0RC0LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD1LF_1LA0RE_0LC0RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_01 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1RG0LE_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1LG0RE_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_02 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RA1LD_0RE0LF_1LG1RA_1LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_1LA1RD_0LE0RF_1RG1LA_1RG0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RG1RD_1LE1RA_1LA0LE_1RA---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1LG1LD_1RE1LA_1RA0RE_1LA---_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_04 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LG_1LE0LC_1RF1LE_1LC0RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD1RG_1RE0RC_1LF1RE_1RC0LE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3641_05 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RE_1LE0RA_1LG0LF_0LE0RC_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LE_1RE0LA_1RG0RF_0RE0LC_1RC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_06 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD0RG_0LE0LF_1LB1LA_0LD---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1RD0LG_0RE0RF_1RB1RA_0RD---_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_07 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0RF_1LB0LA_---1LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0LF_1RB0RA_---1RG_0RE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_08 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1RF_1RA1LE_0LD1LD_1RG0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1LF_1LA1RE_0RD1RD_1LG0LD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_09 : ~halts (TM_from_str "1RB1RC_0RC1RE_0RD---_0RE0LG_1RF1RA_1LD0RG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_0LD---_0LE0RG_1LF1LA_1RD0LG_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_10 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RA_0LE1RG_0RG0LF_1LE1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LA_0RE1LG_0LG0RF_1RE1LD_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_11 : ~halts (TM_from_str "1RB1RC_1LA0LF_---1LD_1LF0LE_1LD0LC_0RG1RF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_---1RD_1RF0RE_1RD0RC_0LG1LF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_1RE1LC_1RB1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_1LE1RC_1LB1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_13 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RF0LC_0RA0LG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LF0RC_0LA0RG_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_14 : ~halts (TM_from_str "1RB1RC_1LA1LF_1RF1LD_---0LE_1RA0LC_1LG0RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_1LF1RD_---0RE_1LA0RC_1RG0LA_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_15 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RF1LD_1LE0RE_1LB1RG_---0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LF1RD_1RE0LE_1RB1LG_---0RG_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_16 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LE0LD_0LB0LA_0LF0RD_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0RE0RD_0RB0RA_0RF0LD_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_17 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RE0LD_1LE1LB_0RF1LG_---1RA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1LE0RD_1RE1RB_0LF1RG_---1LA_0RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_18 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_0LF1RG_0RD1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_0RF1LG_0LD1LF_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG0LD_1LE0LC_1LA1LE_1RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LG0RD_1RE0RC_1RA1RE_1LG0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_20 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_0RE1LG_1RB1LA_1LB0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_0LE1RG_1LB1RA_1RB0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_21 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD1LC_0RE0LG_1RB0RF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD1RC_0LE0RG_1LB0LF_1LA1LB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_22 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_1LF1LE_1LD1LD_1LG0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_1RF1RE_1RD1RD_1RG0RD_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_23 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_1LC1LD_0LF0RF_0RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_1RC1RD_0RF0LF_0LG0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3641_24 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RE_1RA1LE_1RA1RF_0RG0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LE_1LA1RE_1LA1LF_0LG0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
