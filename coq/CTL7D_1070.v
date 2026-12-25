(* CTL7D_1070.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1070) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RE_0LA0RG_0RE1RB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LE_0RA0LG_0LE1LB_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1070_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RG_1LA0RG_1LF1LB_0RD1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LG_1RA0LG_1RF1RB_0LD1RG_1LD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_02 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RD_1RB1RC_---1LF_1LG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LD_1LB1LC_---1RF_1RG0RF_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_03 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0LF_0LE0RB_---1LF_1LC0LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0RF_0RE0LB_---1RF_1RC0RG_0RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_04 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0LG_1LE0RF_1LC1LD_---0RB_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0RG_1RE0LF_1RC1RD_---0LB_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_05 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RF_1LA1RG_0LA0RF_0LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LF_1RA1LG_0RA0LF_0RA0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_06 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1LA1LF_0LB1LA_1RB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1RA1RF_0RB1RA_1LB1LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_07 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1LA1RF_0LB1LA_1RB1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1RA1LF_0RB1RA_1LB1RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_08 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1LA1RF_0LB1LA_1RB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1RA1LF_0RB1RA_1LB1LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_09 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RE_1LA0RB_0LA1LF_0LE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0LE_1RA0LB_0RA1RF_0RE1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_10 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RF_0LA0RB_0LD0LG_1LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0LF_0RA0LB_0RD0RG_1RG0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1070_11 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LC1RD_1LG0RE_1RF1LF_0LA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RC1LD_1RG0LE_1LF1RF_0RA1LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_12 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0LE_1LC1LE_1RF1LA_0RA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0RE_1RC1RE_1LF1RA_0LA1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_0RB1LF_1LG0LE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_0LB1RF_1RG0RE_0RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_14 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_0RB1LF_1LG0LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_0LB1RF_1RG0RE_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_15 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1LA0LF_1LG0RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1RA0RF_1RG0LG_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_16 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1LB0LF_1LG0LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1RB0RF_1RG0RB_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_17 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1LF0LG_0RC0LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1RF0RG_0LC0RE_1RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_18 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1RA0LF_1LG0LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1LA0RF_1RG0RB_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_19 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RD_0LA0RF_1LB1LG_0LA0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LD_0RA0LF_1RB1RG_0RA0LB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1070_20 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LE1LE_0RB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LF_0RE1RE_0LB0RD_1LA1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_21 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RF_1LA0LA_0LF1LG_1RB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LF_1RA0RA_0RF1RG_1LB1RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_22 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD1LC_1LA0RC_1LF0LG_---1RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD1RC_1RA0LC_1RF0RG_---1LA_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_23 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RA_0LE1LD_1RF0LE_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA1LA_0RE1RD_1LF0RE_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1070_24 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RC_1LF1LE_1RG1LB_0LA0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA1LC_1RF1RE_1LG1RB_0RA0LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
