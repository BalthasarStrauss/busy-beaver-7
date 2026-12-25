(* CTL7D_836.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 836) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RD_1RG0LE_1RA0LF_0LC0RF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LD_1LG0RE_1LA0RF_0RC0LF_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LF_0LE0RG_1RF1LE_1RA0LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RF_0RE0LG_1LF1RE_1LA0RC_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_02 : ~halts (TM_from_str "1RB---_0LC0LF_0RE1LD_1LE0LG_1RB1RF_1LB1RC_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LE1RD_1RE0RG_1LB1LF_1RB1LC_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_03 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_0RA0LG_1RF1LA_1RB0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RD1RC_0LA0RG_1LF1RA_1LB0LG_1LD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RB_1RE0LC_0LF1LE_1RA0LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LB_1LE0RC_0RF1RE_1LA0RD_1LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_05 : ~halts (TM_from_str "1RB---_0LC1LB_0LE1LD_0LC0LD_1RE0RF_1RG1RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RE1RD_0RC0RD_1LE0LF_1LG1LF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_06 : ~halts (TM_from_str "1RB---_0LC1LB_0LG1RD_1LE0RF_1RF0LD_1RB1RC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RG1LD_1RE0LF_1LF0RD_1LB1LC_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_836_07 : ~halts (TM_from_str "1RB---_0LC1LF_1RG1LD_1LE0LA_1RE0LB_1RF0RC_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LG1RD_1RE0RA_1LE0RB_1LF0LC_1RF0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_08 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1LC_0RE0LF_1RF1RE_0RA1RB_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1RC_0LE0RF_1LF1LE_0LA1LB_0LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_09 : ~halts (TM_from_str "1RB---_0LC1RC_0RD1RD_1LE0RB_1LF0RB_1LG0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LD1LD_1RE0LB_1RF0LB_1RG0RE_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_836_10 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE1LB_0LG0RF_1LB1LD_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1LD0LB_1RE1RB_0RG0LF_1RB1RD_1RF0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_1RE0LC_0RF1LB_0RG0RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_1LE0RC_0LF1RB_0LG0LA_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_12 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LE0LG_1LF1RB_1LD0RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RE0RG_1RF1LB_1RD0LB_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_836_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LA_1LE1LB_0RB1RE_1LG1RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RA_1RE1RB_0LB1LE_1RG1LC_1LC0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_14 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LE_1LD0RC_0LF1LE_0LG0LE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RE_1RD0LC_0RF1RE_0RG0RE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_15 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_0RE0RA_1LF0RA_0LG1LB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD1RG_0LE0LA_1RF0LA_0RG1RB_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_836_16 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LC_1RB0RG_1RF1LB_1LG1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RC_1LB0LG_1LF1RB_1RG1LA_1RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_17 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_1LE0LC_0RF0LD_1RC1LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_1RE0RC_0LF0RD_1LC1RA_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_18 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RB_1LE0LG_0RF0LD_1RG0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LB_1RE0RG_0LF0RD_1LG0RG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_19 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RC_1RE0LE_1LD0LF_0LD1RA_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1LC_1LE0RE_1RD0RF_0RD1LA_1LG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_20 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LD_0RF0LC_1RF0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0RD_0LF0RC_1LF0LA_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_21 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE0RB_0RG0LF_1LC1LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RD_1RE0LB_0LG0RF_1RC1RG_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_22 : ~halts (TM_from_str "1RB---_0RC1LB_0RD0RG_1LE0RA_1LF0LF_0LG0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0LD0LG_1RE0LA_1RF0RF_0RG0RE_1LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_23 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RG1LD_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LG1RD_0LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_836_24 : ~halts (TM_from_str "1RB---_0RC1LD_1LC0RB_0LE1LD_0LF0LD_1RG1RD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RC0LB_0RE1RD_0RF0RD_1LG1LD_1RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
