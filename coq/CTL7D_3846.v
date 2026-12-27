(* CTL7D_3846.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3846) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0RF_1LE1RG_1LF0LF_1RC0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0RC_1LD0LF_1RE1LG_1RF0RF_1LC0RE_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LE1LD_1LC0LD_1RF0LF_1RA0RG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RE1RD_1RC0RD_1LF0RF_1LA0LG_0LD0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_02 : ~halts (TM_from_str "1RB---_0LC0LF_1RF0RD_1LE1LA_0LB0LG_1LE0RC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LF0LD_1RE1RA_0RB0RG_1RE0LC_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RD1LD_0RE0LF_1LB1RA_0LG1LB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LD1RD_0LE0RF_1RB1LA_0RG1RB_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_04 : ~halts (TM_from_str "1RB---_0LC0RC_1RF0LD_1LE0LF_1LB1RG_1RG0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LF0RD_1RE0RF_1RB1LG_1LG0LA_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_05 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_0RA0LG_1RF1LF_1RB0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RD1RC_0LA0RG_1LF1RF_1LB0LG_1LD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_0LE0LG_0RA1RF_1RG0RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_0RE0RG_0LA1LF_1LG0LA_0RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_07 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE1LC_0RG1RF_1RC0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE1RC_0LG1LF_1LC0RG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_08 : ~halts (TM_from_str "1RB---_0LC1LG_0RE1LD_0LB0LD_1RF0RD_1LB0RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_0LE1RD_0RB0RD_1LF0LD_1RB0LF_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_09 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RE_1LB1LD_0LA0RF_1RG1RF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LE_1RB1RD_0RA0LF_1LG1LF_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_10 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RF_1LE1RG_1LC0LE_0LD0RF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LF_1RE1LG_1RC0RE_0RD0LF_0LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE0LD_1RF0LC_1RE0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LG_0RE0RD_1LF0RC_1LE0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1RE1RA_1LB1LE_1LB0LF_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LG_1LE1LA_1RB1RE_1RB0RF_0LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_13 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_1RF1RA_0LF0LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_1LF1LA_0RF0RA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RG_0RD0RE_1LE0LF_0LA1RA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LG_0LD0LE_1RE0RF_0RA1LA_1RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_15 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RB_1RE0LG_1RF1RE_1LG0RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LB_1LE0RG_1LF1LE_1RG0LA_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_16 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE0LG_1RA0RF_1LC0RB_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LE_0RE0RG_1LA0LF_1RC0LB_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_17 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1LE0LC_1RF0LD_0LB0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1RE0RC_1LF0RD_0RB0LG_0LC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3846_18 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1RE_1RE0LF_1LE0LD_1RA0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1LE_1LE0RF_1RE0RD_1LA0RG_1LB1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_19 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LC_0LE0RC_0RA0LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RC_0RE0LC_0LA0RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_20 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RC_1RE0LE_1LD0LF_0LD1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1LC_1LE0RE_1RD0RF_0RD1LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3846_21 : ~halts (TM_from_str "1RB---_0RC0RG_1LB1LD_0LE0RD_1RA0LF_1LD1LC_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RB1RD_0RE0LD_1LA0RF_1RD1RC_1RF1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_22 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RB_1LE0RC_1LF0LC_1RB0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LB_1RE0LC_1RF0RC_1LB0RB_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_23 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LF_1RE0RB_1LF1RD_1RA0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RF_1LE0LB_1RF1LD_1LA0RG_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3846_24 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1RB0LE_1LF0LF_1RD1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1LB0RE_1RF0RF_1LD1RF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
