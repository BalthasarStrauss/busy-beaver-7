(* CTL7D_021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 21) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_00 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE1RB_0LF0LE_0RA0LG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE1LB_0RF0RE_0LA0RG_1RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RE_1RC1LE_1RF0LG_1LG0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LE_1LC1RE_1LF0RG_1RG0RE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_02 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LG_0LE0LF_1RE1RC_1RA0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RG_0RE0RF_1LE1LC_1LA0RD_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LC_1RA1LF_0LD1LF_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RC_1LA1RF_0RD1RF_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_04 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_05 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_1RA0LF_1LD0RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_1LA0RF_1RD0LG_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_07 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RG_0LE1LC_0RA0LF_1LG0LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LG_0RE1RC_0LA0RF_1RG0RB_0LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_08 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RG_0LE1LC_0RA0LF_1LG1LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LG_0RE1RC_0LA0RF_1RG1RD_0LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_09 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_1LE0RC_0LF0LE_1RA0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_1RE0LC_0RF0RE_1LA0RG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_10 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_1LE0LE_1RE0LF_1LG1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_1RE0RE_1LE0RF_1RG1RG_1LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_1LE1RB_0RG0LF_0LE0LD_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_1RE1LB_0LG0RF_0RE0RD_0LD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_12 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RB_1RE1LA_0RF1RF_1LG0RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD0LB_1LE1RA_0LF1LF_1RG0LE_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_13 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1LF_1RA1RE_0RD0RF_0RB0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD1RF_1LA1LE_0LD0LF_0LB0RG_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_14 : ~halts (TM_from_str "1RB---_1LB1RC_0RB1RD_0RC0LE_0LG1LF_1LC1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LB1LD_0LC0RE_0RG1RF_1RC1RD_0RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_15 : ~halts (TM_from_str "1RB---_1LC0LB_0LE0LD_1LB1RF_1RF1RA_0RD0RG_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RE0RD_1RB1LF_1LF1LA_0LD0LG_0RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_16 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LB_0LF1RE_0RD1RD_0RG0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LD1RB_0RF1LE_0LD1LD_0LG0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_17 : ~halts (TM_from_str "1RB---_1LC0LE_1RB0LD_1RE0LC_0RF0RG_1RF1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LB0RD_1LE0RC_0LF0LG_1LF1LA_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_18 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0LD_1LE0LC_1RF0RD_1RG0RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RE0RD_1RE0RC_1LF0LD_1LG0LE_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_19 : ~halts (TM_from_str "1RB---_1LC0LF_0RG0LD_0LE0LD_0LF1LE_1RF1RC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LG0RD_0RE0RD_0RF1RE_1LF1LC_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_20 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0LD_0RD0LE_0RC1RE_1LG1RA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RF0RD_0LD0RE_0LC1LE_1RG1LA_0LE0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_21 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0RD_1RC0LE_1LB1RA_0RE0RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF0LD_1LC0RE_1RB1LA_0LE0LG_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_22 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1RD_1RB1LE_1LF1LD_0RC0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LG1LD_1LB1RE_1RF1RD_0LC0RB_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_23 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LB0RG_0RA0RF_1RC1RF_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RB0LG_0LA0LF_1LC1LF_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_021_24 : ~halts (TM_from_str "1RB---_1LC0LG_0RG0LD_0LE0LD_0LF1LE_1RF1RC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LG0RD_0RE0RD_0RF1RE_1LF1LC_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
