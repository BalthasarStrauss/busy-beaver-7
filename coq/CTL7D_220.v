(* CTL7D_220.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 220) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_00 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RE_0LB0LE_1RA0RF_1LD0RG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LE_0RB0RE_1LA0LF_1RD0LG_0LG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_01 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LG_1RE0LF_1LF0LD_1RA1LG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RG_1LE0RF_1RF0RD_1LA1RG_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_02 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_03 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_04 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_05 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_06 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_07 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_08 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE1RG_0LF1LE_0RB1LD_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE1LG_0RF1RE_0LB1RD_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_09 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RE_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LE_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_11 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RE_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LE_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_12 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LE0LD_1LB0LA_1LD0LB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1RE0RD_1RB0RA_1RD0RB_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_13 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1LB1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_14 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1LB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_15 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LB_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RB_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_16 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LB_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RB_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_17 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_18 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RG_1RE0LE_1LD0LF_1LC0RA_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LG_1LE0RE_1RD0RF_1RC0LA_0RF0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LD_0LE1LC_1RA1LG_0RE0RF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RD_0RE1RC_1LA1RG_0LE0LF_0LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_20 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LD_0LE1LC_1RA1LG_0RG0RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RD_0RE1RC_1LA1RG_0LG0LF_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_220_21 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_0RB0LE_1RD1LC_1RG0RB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_0LB0RE_1LD1RC_1LG0LB_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RC0LC_1LC0RA_1LF0RG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LC0RC_1RC0LA_1RF0LG_0LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_24 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
