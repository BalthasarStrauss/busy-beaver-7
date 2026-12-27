(* CTL7D_5479.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5479) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LA0LD_1LB1LD_1RF0LG_0RD1RE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RA0RD_1RB1RD_1LF0RG_0LD1LE_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_01 : ~halts (TM_from_str "1RB---_0LC1LF_1RC0RD_1RE1RD_1LB0LF_1LA1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LC0LD_1LE1LD_1RB0RF_1RA1RG_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_02 : ~halts (TM_from_str "1RB---_0LC1RE_0RF1LD_1LE0LB_1LC0RG_0RA1RF_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF1RD_1RE0RB_1RC0LG_0LA1LF_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5479_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LG0RD_0RE0LA_1RF0LG_1RC1LF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RG0LD_0LE0RA_1LF0RG_1LC1RF_0RD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_04 : ~halts (TM_from_str "1RB---_0RC---_1LD0RD_0LE1RE_0RG0LF_1LE0LB_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1RD0LD_0RE1LE_0LG0RF_1RE0RB_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_05 : ~halts (TM_from_str "1RB---_0RC0LE_1LB0RD_1LE1RD_1LF0LG_1LC1LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB0LD_1RE1LD_1RF0RG_1RC1RD_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_06 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_1LE1RG_1LB0LB_1LA1LD_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LC_1RE1LG_1RB0RB_1RA1RD_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD---_0LE0RG_0LD1RA_0LC1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD---_0RE0LG_0RD1LA_0RC1RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD---_1LD1LE_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD---_1RD1RE_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_09 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RB_1LE1RD_0RD1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LB_1RE1LD_0LD1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RB_1RE1LF_1LD---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LB_1LE1RF_1RD---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_11 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0LB_0LE1RA_1LF0RB_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0RB_0RE1LA_1RF0LB_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_12 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0LF_0LE1RA_1LF0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0RF_0RE1LA_1RF0LG_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RF_0RF0LC_0RB1RD_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0LF_0LF0RC_0LB1LD_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1LC1RA_0LE0LF_0RA0RE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RE_1RC1LA_0RE0RF_0LA0LE_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_15 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_1RE1LE_1LF1RC_1RD1LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_1LE1RE_1RF1LC_1LD1RG_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_16 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RC_1LA0RF_1LG0LB_1LE0RF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LC_1RA0LF_1RG0RB_1RE0LF_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_17 : ~halts (TM_from_str "1RB---_0RC1LE_1LD---_0LD1RA_1LF0RF_0RB0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD---_0RD1LA_1RF0LF_0LB0LG_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5479_18 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RF_1RE1LE_0LF0RA_1LG0RF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LF_1LE1RE_0RF0LA_1RG0LF_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LC_0LE0RG_1LA0LC_1RB0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RC_0RE0LG_1RA0RC_1LB0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5479_20 : ~halts (TM_from_str "1RB---_1LB0RC_0LA1RD_1RE1RG_1LF1LE_0RB0LE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RA1LD_1LE1LG_1RF1RE_0LB0RE_1LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_21 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_1LB0LA_0RG0RF_1LB1RE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1RD_1RB0RA_0LG0LF_1RB1LE_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_22 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1LB_0RE1RD_0LA1RF_1RE0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LD1RB_0LE1LD_0RA1LF_1LE0LG_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_23 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_0LB1LE_1RF0LC_0RE0LG_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_0RB1RE_1LF0RC_0LE0RG_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5479_24 : ~halts (TM_from_str "1RB---_1LC0LG_0RG0LD_0LE0RA_0LF1LD_0RF1RG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LG0RD_0RE0LA_0RF1RD_0LF1LG_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
