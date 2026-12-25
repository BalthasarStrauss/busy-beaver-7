(* CTL7D_221.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 221) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_0RE0LD_0LF1RG_0LG1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_0LE0RD_0RF1LG_0RG1RE_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_0RG0LE_0RC0LF_0LE1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_0LG0RE_0LC0RF_0RE1RG_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_02 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_1LF1LE_1LG0LD_0RB0LD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_1RF1RE_1RG0RD_0LB0RD_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RC_0LF1LE_0RG0LA_0RB0LD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LC_0RF1RE_0LG0RA_0LB0RD_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_04 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RD_1RE0LE_0LG0RF_0RG0LA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LD_1LE0RE_0RG0LF_0LG0RA_1RC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_05 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RF_1RA0LE_0LG0LD_1RA0LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LF_1LA0RE_0RG0RD_1LA0RA_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_06 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RA_1LF1LE_1LG0LD_0RB0LD_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LA_1RF1RE_1RG0RD_0LB0RD_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_07 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RF_1LE1LD_0LF0LE_0RA0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LF_1RE1RD_0RF0RE_0LA0LG_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_08 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LG_1LE1RF_0LC1RB_0RD1RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RG_1RE1LF_0RC1LB_0LD1LA_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_09 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LG_1LE1RF_0LC1RD_0RD1RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RG_1RE1LF_0RC1LD_0LD1LA_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_10 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1RB_1LE0RC_1LB1LF_1LG0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD1LB_1RE0LC_1RB1RF_1RG0RE_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_11 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0LF1RE_0RD0LD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0RF1LE_0LD0RD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_12 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0LF1RE_0RD0LG_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0RF1LE_0LD0RG_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0LF1RE_0RD0RD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0RF1LE_0LD0LD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0LF1RE_1LD0RD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0RF1LE_1RD0LD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_15 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RD_1RE0LD_1LF1RA_1LG0LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LD_1LE0RD_1RF1LA_1RG0RF_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_16 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RG_1RF0LE_0LF1LE_0RA1RC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LG_1LF0RE_0RF1RE_0LA1LC_1LD0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_17 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LC_0RA1RE_0LF0RG_1RD0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD1RC_0LA1LE_0RF0LG_1LD0RC_1LF0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_18 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LB_1LE0RC_0LF0LE_1LA1LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RB_1RE0LC_0RF0RE_1RA1RD_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_221_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LC0LD_0RF0LE_1RF0LF_1LE1LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RC0RD_0LF0RE_1LF0RF_1RE1RB_0LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_221_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LC0RD_1LE1RD_1RE0LF_0LE1LB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RC0LD_1RE1LD_1LE0RF_0RE1RB_0LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_221_21 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RF0LE_1RA0LC_0RB1LB_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LF0RE_1LA0RC_0LB1RB_1LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_0RB0LC_1LF0RA_0LC0LF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_0LB0RC_1RF0LA_0RC0RF_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LF_1LE0LE_1RF0LD_1RC0RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RF_1RE0RE_1LF0RD_1LC0LA_1RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_221_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0LF1RE_0RD0LD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0RF1LE_0LD0RD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
