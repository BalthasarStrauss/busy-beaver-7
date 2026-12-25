(* CTL7D_056.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 56) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RE0LD_1LB1LC_0RF1RC_1LD1RA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LE0RD_1RB1RC_0LF1LC_1RD1LA_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_01 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LC_0RE0RC_0LF1RG_1LB0LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LD0RC_0LE0LC_0RF1LG_1RB0RA_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_02 : ~halts (TM_from_str "1RB---_0LC1LG_0RD1LB_1RE0LA_1RF0RD_0RA1RD_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_0LD1RB_1LE0RA_1LF0LD_0LA1LD_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_056_03 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1LD_1RE0RB_0RG1LF_0LC1LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RG1RD_1LE0LB_0LG1RF_0RC1RC_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_056_04 : ~halts (TM_from_str "1RB---_0LC1RF_0LE1LD_1LC0RB_0RA1LD_1RG0RB_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0RE1RD_1RC0LB_0LA1RD_1LG0LB_0LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_05 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RA_1LA0RA_1LG0LF_1LB0LE_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LA_1RA0LA_1RG0RF_1RB0RE_0RC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_06 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RF_1LE0RC_1LG0LF_0LG1RB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LF_1RE0LC_1RG0RF_0RG1LB_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_056_07 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RA_0RE0LG_1RF0LD_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LA_0LE0RG_1LF0RD_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_08 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0RF_1RA0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_0RE0LF_1LA0RF_1RG0LA_0RE0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1LE0LC_0RF0LD_0RB1RC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_1RE0RC_0LF0RD_0LB1LC_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1LE0LC_0RF0LD_1RD1RC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_1RE0RC_0LF0RD_1LD1LC_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RB_1LE1LA_1LF1LE_1RB0LD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LB_1RE1RA_1RF1RE_1LB0RD_0LF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LC_1RA0LF_0RB1LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0RC_1LA0RF_0LB1RD_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_0LE1RB_1LF1LD_0RD0LD_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_0RE1LB_1RF1RD_0LD0RD_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_14 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LE0LB_1LB0LE_1RC1RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0RE0RB_1RB0RE_1LC1LE_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_15 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LF_0RD1RE_1RF1RB_1LG1LC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RF_0LD1LE_1LF1LB_1RG1RC_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_16 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE1RB_1LF1LG_0LB0LC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE1LB_1RF1RG_0RB0RC_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_17 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1LE0RC_0LF0LE_1RA0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1RE0LC_0RF0RE_1LA0RG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_18 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE0LB_1LC1LG_1LC0LE_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE0RB_1RC1RG_1RC0RE_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_056_19 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE0LG_0LF0LE_0RA0LD_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE0RG_0RF0RE_0LA0RD_0LD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_20 : ~halts (TM_from_str "1RB---_1LB1LC_1RB0LD_1RE1LA_0RF1RF_1LG0RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LB0RD_1LE1RA_0LF1LF_1RG0LE_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_21 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0LD_1LE0LC_1RF0RD_1RG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RE0RD_1RE0RC_1LF0LD_1LG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_22 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0LC_0LE1LD_1RE1RF_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD0RC_0RE1RD_1LE1LF_0LG0RC_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_23 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1LE0LC_1RB1LC_1RF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RF0RD_1RE0RC_1LB1RC_1LF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_056_24 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RA0LC_1RF1RC_0LG0RC_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE0RD_1LA0RC_1LF1LC_0RG0LC_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
