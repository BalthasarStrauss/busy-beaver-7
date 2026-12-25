(* CTL7D_1031.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1031) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_00 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RC_1RE0LG_0LA1LC_0LB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LC_1LE0RG_0RA1RC_0RB1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD---_0RE1LE_1LF1RG_1LD1LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD---_0LE1RE_1RF1LG_1RD1RA_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LC0RD_1RE---_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0RC0LD_1LE---_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RF_1LE0RA_1LA0LD_0LA1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LF_1RE0LA_1RA0RD_0RA1RD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0LA0RE_1LF1RE_1LA0LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0RA0LE_1RF1LE_1RA0RD_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_05 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RA1RD_1RE---_1RF0LA_1LA0RE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LA1LD_1LE---_1LF0RA_1RA0LE_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_06 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RD1LA_0RE1RF_1LF0RA_0LC---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LD1RA_0LE1LF_1RF0LA_0RC---_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RD1LB_1RE---_1LC0RB_1RC0LA_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_0LD1RB_1LE---_1RC0LB_1LC0RA_0RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_08 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0LE1LF_1LF1LB_0LA0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0RE1RF_1RF1RB_0RA0LA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_0RE1LA_1LF0LB_1RF1LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_0LE1RA_1RF0RB_1LF1RC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_10 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RG_1LE1LC_0RF0LD_---1RA_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LG_1RE1RC_0LF0RD_---1LA_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_11 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RF_1LE0LF_0LA1LD_0RD1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD0LF_1RE0RF_0RA1RD_0LD1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1RF_0LE0RE_0LA1LD_1RG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1LF_0RE0LE_0RA1RD_1LG---_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_13 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD---_1RE1LG_0RF1RD_1RG1RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD---_1LE1RG_0LF1LD_1LG1LA_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_14 : ~halts (TM_from_str "1RB0LG_0RC1LD_1RD0LA_1LE1RF_1RD0RB_1RC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1LD0RA_1RE1LF_1LD0LB_1LC1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_15 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RA_1LB1LF_1LA1RD_---0LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LA_1RB1RF_1RA1LD_---0RA_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1031_16 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RF_0RE0RA_0LF0LA_1LA---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1LF_0LE0LA_0RF0RA_1RA---_1RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_17 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1LE_0LC0RA_1RF1LC_1RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1RE_0RC0LA_1LF1RC_1LA0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_18 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_1LE1LC_0RC0LD_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_1RE1RC_0LC0RD_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD0LC_0RE0RF_1LG0LF_1RC---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD0RC_0LE0LF_1RG0RF_1LC---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_20 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RD1LA_1LE0LD_0LF1LF_1RB1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LD1RA_1RE0RD_0RF1RF_1LB1LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_21 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_0RE0LA_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1LB_0LE0RA_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF1LA_1RE1LA_0RB0LF_---1RA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LF1RA_1LE1RA_0LB0RF_---1LA_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1031_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LF_1RF1LE_0LC1RB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RF_1LF1RE_0RC1LB_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1031_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0LD_0RE0LF_0RB1RD_1RB1RG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_---0RD_0LE0RF_0LB1LD_1LB1LG_1RD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
