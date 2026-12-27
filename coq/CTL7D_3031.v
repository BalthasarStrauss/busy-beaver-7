(* CTL7D_3031.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3031) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LA1LD_0LE1LE_1RF0LC_0RG0RD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RA1RD_0RE1RE_1LF0RC_0LG0LD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1LE1LD_1LA0RB_1RB1RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1RE1RD_1RA0LB_1LB1LG_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LD_0RB1RE_1RA1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LE1RD_0LB1LE_1LA1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_03 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LE1RD_1LB0RF_1RG1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_0RE1LD_1RB0LF_1LG1RE_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RG1LD_1LE1RD_1LF1LB_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LG1RD_1RE1LD_1RF1RB_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LB_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_06 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_07 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_1RE0LD_0RC1LB_1LD1RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LF_1LE0RD_0LC1RB_1RD1LG_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3031_08 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_1LE0LE_0LB0RF_0RB1LD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_1RE0RE_0RB0LF_0LB1RD_0LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_09 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RG_0LA0RE_1LF0LG_1LG1LF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LG_0RA0LE_1RF0RG_1RG1RF_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_10 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LF_1RE1RA_1LC0LG_0LB0LF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RF_1LE1LA_1RC0RG_0RB0RF_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RA_1RE1LB_1RF1LE_0LC0RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LA_1LE1RB_1LF1RE_0RC0LG_0RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3031_12 : ~halts (TM_from_str "1RB---_1RC0LF_0LC1RD_1LE0RG_0LB1RF_1LB0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RC1LD_1RE0LG_0RB1LF_1RB0LD_0RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RG_1LF0LF_0LB0LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_1RE0LG_1RF0RF_0RB0RE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_14 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RB_1RE0RD_0LF0RA_---1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LB_1LE0LD_0RF0LA_---1RG_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_15 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LE1RD_0LF0RC_1LB1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RE1LD_0RF0LC_1RB1RB_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3031_16 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RB_0RE1RA_1RF0LB_1LG0RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LB_0LE1LA_1LF0RB_1RG0LF_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_17 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RC_1RE0LF_1LD0LB_0LG0LD_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LC_1LE0RF_1RD0RB_0RG0RD_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3031_18 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_1RE1LD_1RA0LF_0RC0LE_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD1LG_1LE1RD_1LA0RF_0LC0RE_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_19 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_1RF0LC_1LC1LA_0LB0RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_1LF0RC_1RC1RA_0RB0LG_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_20 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_0LF1LB_0RG0LD_0LB1LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LG_0RF1RB_0LG0RD_0RB1RF_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_21 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LC_0RE0LG_1RF0RA_1LD0RG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD1RC_0LE0RG_1LF0LA_1RD0LG_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_22 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RF_1LE1RB_1RA1LC_1LG0LF_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LF_1RE1LB_1LA1RC_1RG0RF_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LC1LD_0LE1LD_0RA0LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RC1RD_0RE1RD_0LA0RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3031_24 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RE_1LE0RA_1RC0LF_1LE0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LE_1RE0LA_1LC0RF_1RE0RG_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
