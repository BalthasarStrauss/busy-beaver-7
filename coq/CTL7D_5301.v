(* CTL7D_5301.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB1LF_0RD1RF_0RC---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1RB1RF_0LD1LF_0LC---_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_01 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RD1RF_1LF1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LD1LF_1RF1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_02 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LE_0RG1RF_0RC---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RE_0LG1LF_0LC---_1RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LE_0RG1RF_0RC---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RE_0LG1LF_0LC---_1RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0LF1RF_0RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0RF1LF_0LC1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_0RD1RF_0RC---_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_0LD1LF_0LC---_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB1LE_0RG1RF_0RC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB1RE_0LG1LF_0LC---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_07 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RE1RB_---0LC_1LF0RG_1LB0LB_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LE1LB_---0RC_1RF0LG_1RB0RB_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5301_08 : ~halts (TM_from_str "1RB1RF_0LC1LE_1LD1LC_1LA0LC_1RF1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1RD1RC_1RA0RC_1LF1LE_0LG0LA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RE1LG_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1LE1RG_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD1LB_0RE1LE_0RA0LC_---0RG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD1RB_0LE1RE_0LA0RC_---0LG_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5301_11 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_0LE1LB_1RA1LC_0RE0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_0RE1RB_1LA1RC_0LE0LC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5301_12 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RA1LD_0RB0LE_1LA0LF_1RD1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1LA1RD_0LB0RE_1RA0RF_1LD1RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_13 : ~halts (TM_from_str "1RB1RG_1LC0LE_---0RD_1LE1LD_0LF0LD_1RG1LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_---0LD_1RE1RD_0RF0RD_1LG1RB_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_14 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD1LC_0LE0LB_1RF0LF_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD1RC_0RE0RB_1LF0RF_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_15 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD1LC_1LE0LB_1RF0RA_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD1RC_1RE0RB_1LF0LA_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_16 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LD_0RA0LG_1LF1LE_1LB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RD_0LA0RG_1RF1RE_1RB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5301_17 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1RB_1LE0LA_1LF0LE_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1LB_1RE0RA_1RF0RE_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
