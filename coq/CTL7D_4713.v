(* CTL7D_4713.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4713) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LC1RD_1RF0RE_1RC---_0RB0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RC1LD_1LF0LE_1LC---_0LB0LG_1RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG---_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG---_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_02 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_1LF0LE_1LG1LD_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_1RF0RE_1RG1RD_1LA0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RD_1LE1RD_0RC1LF_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD0LD_1RE1LD_0LC1RF_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RC_1LE1RB_0LD0LF_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LC_1RE1LB_0RD0RF_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LB0LD_1RD1RA_0RF1RF_0RB0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RB0RD_1LD1LA_0LF1LF_0LB0RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RA_0LF0LE_1LF0LD_0RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LA_0RF0RE_1RF0RD_0LB0RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_07 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0RF1LF_0LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0LF1RF_0RG0RD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_08 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RG_1LE1LD_1LF0LE_0RA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD0LG_1RE1RD_1RF0RE_0LA0RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_09 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RG_1LE1LD_1LF0LE_1RB0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD0LG_1RE1RD_1RF0RE_1LB0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1RC1LE_1LG1LF_1LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1LC1RE_1RG1RF_1RA0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_11 : ~halts (TM_from_str "1RB1LB_1RC1RE_0LD---_1RE1LD_1RA0LF_1RG1LF_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_0RD---_1LE1RD_1LA0RF_1LG1RF_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD1LE_1LG1RE_1RB0LF_1LE0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD1RE_1RG1LE_1LB0RF_1RE0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE0LC_1RF1RE_1LF1LA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE0RC_1LF1LE_1RF1RA_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4713_14 : ~halts (TM_from_str "1RB1LC_1LA---_0RD1LA_1LF0RE_1RD1RE_1LC0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0LD1RA_1RF0LE_1LD1LE_1RC0RG_0RC0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_15 : ~halts (TM_from_str "1RB1LC_1LC---_0LG1LD_1RE0LF_1LF1RD_0RD1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0RG1RD_1LE0RF_1RF1LD_0LD1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_16 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RG_1LA0LA_1RF1RB_0LA---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LG_1RA0RA_1LF1LB_0RA---_0RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_0LA0LB_0RD0RF_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_0RA0RB_0LD0LF_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_18 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RB_0LA0LE_0LG1LF_1LA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LB_0RA0RE_0RG1RF_1RA0RD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_19 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1LE_0LG0RB_1LC0LF_1LE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1RE_0RG0LB_1RC0RF_1RE0LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_20 : ~halts (TM_from_str "1RB1LE_0LC---_1RA1RD_1RE0LG_1RF0RD_1LG0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LA1LD_1LE0RG_1LF0LD_1RG0LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_21 : ~halts (TM_from_str "1RB1LE_1LC---_1RD1RC_1LD1LA_1LG0RF_0LC1RE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LD1LC_1RD1RA_1RG0LF_0RC1LE_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_22 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD1LC_0RB0LF_1RB1LD_1LG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD1RC_0LB0RF_1LB1RD_1RG0RE_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4713_23 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RG_1LF0LE_0LF0LD_0RC1LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LG_1RF0RE_0RF0RD_0LC1RA_1LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4713_24 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RC1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LC1LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
