(* CTL7D_025.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 25) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_00 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RF_1LE0RA_1LB0LD_0RG0RE_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LF_1RE0LA_1RB0RD_0LG0LE_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_1RE0LB_0RF0RE_1RG1RD_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_1LE0RB_0LF0LE_1LG1LD_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_1RE1LD_1RF0LE_1LB1RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_1LE1RD_1LF0RE_1RB1LG_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_0RA0LE_0LE1LF_0LG0LA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_0LA0RE_0RE1RF_0RG0RA_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_0RA0LE_0LE1LF_0LG0LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_0LA0RE_0RE1RF_0RG0RA_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_0RA0LE_1RG1LF_0LG0LA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_0LA0RE_1LG1RF_0RG0RA_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_0RG0LE_0LE1LF_0LG0LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_0LG0RE_0RE1RF_0RG0RA_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RA1LE_0LF1LB_1RB1LG_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1LA1RE_0RF1RB_1LB1RG_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_08 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RF_1LE0RB_1LB1LE_1LA0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LF_1RE0LB_1RB1RE_1RA0RG_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_09 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RF_1LE0RB_1LB1LE_1LA0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LF_1RE0LB_1RB1RE_1RA0RG_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_10 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RG_0RF1LB_0LD1LD_1RE0RA_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD1LG_0LF1RB_0RD1RD_1LE0LA_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_025_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_0LB1LB_0RA0LF_0RD1LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LB_0RB1RB_0LA0RF_0LD1RG_0LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_025_12 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_0LC1LB_0RA0LF_1RG1LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LB_0RC1RB_0LA0RF_1LG1RG_0LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_025_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LB_1LB0RG_0RD1LF_0LA0LF_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RB_1RB0LG_0LD1RF_0RA0RF_1RE1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_025_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1RE1RG_1RF0RA_1LG1LC_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1LE1LG_1LF0LA_1RG1RC_0RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_15 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RE_1LE1RF_1RD0LB_0RG1RA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LE_1RE1LF_1LD0RB_0LG1LA_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_16 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RF_1LE0RB_0LG0LD_1LB0RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LF_1RE0LB_0RG0RD_1RB0LA_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_17 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0LC_1RF0LF_1RD1LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0RC_1LF0RF_1LD1RE_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_025_18 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LE_1RE1LF_1LC0RA_1RG1LE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RE_1LE1RF_1RC0LA_1LG1RE_0LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_19 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE0RE_0LB1RB_1LB1LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1RE0LE_0RB1LB_1RB1RE_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_20 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LE_0RB0LC_1LD0RA_0LG0LB_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RE_0LB0RC_1RD0LA_0RG0RB_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_21 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0LF0LE_1LB1LC_0LE1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_0RF0RE_1RB1RC_0RE1LG_0LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_22 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1LF0LC_0RB0RA_0LG1LF_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1RF0RC_0LB0LA_0RG1RF_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_23 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1RB0LE_0RG0LF_0LE0LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1LB0RE_0LG0RF_0RE0RB_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_025_24 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1LB0LE_0LF1RC_1RG0LA_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1RB0RE_0RF1LC_1LG0RA_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
