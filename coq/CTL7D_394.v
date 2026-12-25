(* CTL7D_394.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 394) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_00 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LA0RD_1RE1LF_1RF1RF_1LC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RA0LD_1LE1RF_1LF1LF_1RC0RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE1LC_0RA0LC_1RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1LA1RD_1RE1RC_0LA0RC_1LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_02 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RD1LD_1RE0LC_0LA0RB_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1LD1RD_1LE0RC_0RA0LB_1RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_03 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LC_1RE1RA_1LA0RD_0LG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RC_1LE1LA_1RA0LD_0RG1RD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_04 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LE_1RE1RA_1RF1RA_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RE_1LE1LA_1LF1LA_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_394_05 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1LE0RE_0LA1RF_0LG0RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LC_1RE0LE_0RA1LF_0RG0LA_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_394_06 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RF_1RE0LA_1LD1RB_1LG1RF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LF_1LE0RA_1RD1LB_1RG1LF_0RB0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_394_07 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RG_1LD0RE_1RG1LF_1RA1LE_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LG_1RD0LE_1LG1RF_1LA1RE_0LF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_08 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RG_1LD1RE_1RC1LF_1LE0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LG_1RD1LE_1LC1RF_1RE0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_1RE0LE_1LA0RD_1LG1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_1LE0RE_1RA0LD_1RG1RD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1LG_1RE1LD_0RA1RF_0LC1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD1RG_1LE1RD_0LA1LF_0RC1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_11 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_0RE0RF_1LC1LE_1LG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_0LE0LF_1RC1RE_1RG0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1LC_0RF0RA_1LC0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1RC_0LF0LA_1RC0RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1RB_1LC0LG_1LC0LE_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1LB_1RC0RG_1RC0RE_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_14 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RA_1RE1RF_1LF0LG_1RC1LE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LA_1LE1LF_1RF0RG_1LC1RE_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_15 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RF_1RB1LF_0LE0RA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE0LF_1LB1RF_0RE0LA_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RF_1RB1LF_0LE0RA_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE0LF_1LB1RF_0RE0LA_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_17 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RF_1RB1LF_0LE0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE0LF_1LB1RF_0RE0LA_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_1LE1RG_0LC0LA_0RD0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LC_1RE1LG_0RC0RA_0LD0RA_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_19 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RE_1LE1RG_0RD1LF_0LE0LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LE_1RE1LG_0LD1RF_0RE0RC_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_20 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RG_1LE0RF_1RG1LF_0LE0RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LG_1RE0LF_1LG1RF_0RE0LA_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_21 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD1RC_1LE1RA_1RE1RF_1LB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD1LC_1RE1LA_1LE1LF_1RB1LG_1RA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_22 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LC0LD_1RE0RA_0RB0LG_1LE---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RC0RD_1LE0LA_0LB0RG_1RE---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_23 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD1RE_1LB1LD_0RC1RA_---0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD1LE_1RB1RD_0LC1LA_---0RG_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_394_24 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RG_1LE0LE_0LA0RF_1RA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1LG_1RE0RE_0RA0LF_1LA1RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
