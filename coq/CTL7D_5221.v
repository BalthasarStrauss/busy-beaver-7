(* CTL7D_5221.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5221) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5221_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_1RF0LE_1RE0LC_0RC0RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_1LF0RE_1LE0RC_0LC0LA_1LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RA_0LA0LE_1RD0RF_0LC---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LA_0RA0RE_1LD0LF_0RC---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_0LA0LE_0LA1LD_0LB---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_0RA0RE_0RA1RD_0RB---_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LA0LE_0LF1LD_1RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_0RA0RE_0RF1RD_1LB0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LA0LE_0LF1LD_1RB0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_0RA0RE_0RF1RD_1LB0RF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_05 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RF_0LE0LD_1RE1LC_0RA0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LF_0RE0RD_1LE1RC_0LA0LC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5221_06 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RE_0LF0LC_1LC1RF_1RB0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LE_0RF0RC_1RC1LF_1LB0LA_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB1RB_1RE0LE_1LF0RA_1LD0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RB1LB_1LE0RE_1RF0LA_1RD0RF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_08 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LE1RD_0RB---_1LF1LE_1LG0LF_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RE1LD_0LB---_1RF1RE_1RG0RF_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_09 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA0RA_1LE1RF_0LB0LA_0RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA0LA_1RE1LF_0RB0RA_0LG0RC_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_10 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LF0RF_0RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RF0LF_0LG1LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_11 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LF0RG_---0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RF0LG_---0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LD0LC_1LA0RF_1RF1RC_---0RG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1RD0RC_1RA0LF_1LF1LC_---0LG_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_13 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RG1LD_0LE0RC_1RF0LA_1RD---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1LG1RD_0RE0LC_1LF0RA_1LD---_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_14 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD0LC_1RE0RC_1LF0RG_0RA0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LD0RC_1LE0LC_1RF0LG_0LA0RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_15 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RG1LD_0LE1RG_1LF1LC_0RA---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LG1RD_0RE1LG_1RF1RC_0LA---_1LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_16 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RG1LD_0LE1RG_1LF1LC_1LC---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LG1RD_0RE1LG_1RF1RC_1RC---_1LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_17 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RD0LC_1RE0RC_1LB0RF_1RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1LD0RC_1LE0LC_1RB0LF_1LD1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_18 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1LC_0LA0RE_1LF1RG_0LD---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1RC_0RA0LE_1RF1LG_0RD---_0LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_19 : ~halts (TM_from_str "1RB1LB_1RC---_0RD0RG_1LE1RF_0LE1LF_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_0LD0LG_1RE1LF_0RE1RF_0RA0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_20 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_---1LE_1LD1LF_1LA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_---1RE_1RD1RF_1RA0RG_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_21 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_0LG1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_0RG1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_22 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LD0RF_1LE1LD_0RA0LA_1RE0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_0RD0LF_1RE1RD_0LA0RA_1LE0LG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_23 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RD0RB_1LB0LE_1LB1RF_0RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1LD0LB_1RB0RE_1RB1LF_0LG---_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5221_24 : ~halts (TM_from_str "1RB1LC_0LA0RG_0RD0LF_0RE1LD_1LB1LF_1LA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0LD0RF_0LE1RD_1RB1RF_1RA0RD_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
