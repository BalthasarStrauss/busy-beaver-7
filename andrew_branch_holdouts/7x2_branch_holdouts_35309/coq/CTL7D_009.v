(* CTL7D_009.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 9) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_00 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_03 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LA_1LA0LG_1RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0RA_1RA0RG_1LB1LC_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_04 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LF_1LA0LG_1RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0RF_1RA0RG_1LB1LC_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_05 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LG_1LA0LD_1RB1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0RG_1RA0RD_1LB1LC_0LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_06 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LG_1LA0LD_1RB1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0RG_1RA0RD_1LB1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_07 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0RB_1LA0LG_1RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0LB_1RA0RG_1LB1LC_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_08 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0RG_1LA0LD_1RB1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0LG_1RA0RD_1LB1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_09 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0RG_1LA0LD_1RB1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0LG_1RA0RD_1LB1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_009_10 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_0LA0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_009_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_0LC0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_009_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_1RE0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_13 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LC_1RE0LC_1RA0LF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RC_1LE0RC_1LA0RF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_14 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LC_1RE0LC_1RA1RF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RC_1LE0RC_1LA1LF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_15 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_16 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_17 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_009_18 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD1RE_1RF0LC_0LD0LA_0RA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD1LE_1LF0RC_0RD0RA_0LA1LF_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_19 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA1RF_1RC0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LE_1RB0RD_1LA1LF_1LC0RA_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_20 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_21 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_22 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1LC_1RE0LC_1RA0LF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1RC_1LE0RC_1LA0RF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_23 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1LC_1RE0LC_1RA1RF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1RC_1LE0RC_1LA1LF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG1LE_1RF1LF_0LC0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LA_0RG1RE_1LF1RF_0RC0RF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
