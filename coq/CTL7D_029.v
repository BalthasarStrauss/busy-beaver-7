(* CTL7D_029.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 29) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_01 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_02 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_0RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_03 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_04 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_05 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_06 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_07 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_08 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_09 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LB_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RB_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_11 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RA_1LE1LG_1RB0RF_1LE0LG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LA_1RE1RG_1LB0LF_1RE0RG_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_12 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_13 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RG_1RE0LE_1LD0LF_1LC0RA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LG_1LE0RE_1RD0RF_1RC0LA_0RB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_14 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RG_1RE0LE_1LD0LF_1LC0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LG_1LE0RE_1RD0RF_1RC0LA_0RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_15 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RG_1RE0LE_1LD0LF_1LC0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LG_1LE0RE_1RD0RF_1RC0LA_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LD_1RB0LE_1RG1LC_0LF0RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RD_1LB0RE_1LG1RC_0RF0LA_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_17 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_0RB1RE_1RD1LC_1RG0RB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_0LB1LE_1LD1RC_1LG0LB_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_1LF1LE_1LG0LD_0RB0LD_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_1RF1RE_1RG0RD_0LB0RD_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LB_1LE0LD_0RB0LE_0RG1RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1RB_1RE0RD_0LB0RE_0LG1LA_0LC0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_20 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LG_0RB0LE_1LC0LC_1RB0RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1RG_0LB0RE_1RC0RC_1LB0LG_1RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_21 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LF_0RE0LC_1LC1RA_1RE0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RF_0LE0RC_1RC1LA_1LE0RG_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_029_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RF0LE_1RA0LC_0RB0RD_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LF0RE_1LA0RC_0LB0LD_1LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0LF1RE_0LE0RD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0RF1LE_0RE0LD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_029_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0LF1RE_1LB0RD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0RF1LE_1RB0LD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
