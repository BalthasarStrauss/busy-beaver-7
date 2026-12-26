(* CTL7D_2311.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2311) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_00 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LG_1LE1LF_1LF1LE_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RG_1RE1RF_1RF1RE_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2311_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RA_0RE0LG_1RF1RF_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LA_0LE0RG_1LF1LF_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_02 : ~halts (TM_from_str "1RB---_1LC0LA_0LE0RD_0RB1RD_0LF1LE_0LG0LC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0RE0LD_0LB1LD_0RF1RE_0RG0RC_0LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_03 : ~halts (TM_from_str "1RB---_1LC0LB_0LA0LD_1RE1LC_1RF0RF_1LG1RD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RA0RD_1LE1RC_1LF0LF_1RG1LD_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2311_04 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0LD_1LB1LA_1RF1RB_0RG0RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RE0RD_1RB1RA_1LF1LB_0LG0LE_1RB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_05 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0LD_0LC1RC_1RF1LC_0RA1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE0RD_0RC1LC_1LF1RC_0LA1LG_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RD0RE_1LF0RG_1LF0LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RC_0LD0LE_1RF0LG_1RF0RG_1LA1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LC_0LE0RF_0LB1LD_1RG0RC_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RC_0RE0LF_0RB1RD_1LG0LC_1LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_08 : ~halts (TM_from_str "1RB---_1LC0RB_0RC0LD_1RA1LE_1RB0LF_1LG0LC_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LC0RD_1LA1RE_1LB0RF_1RG0RC_1LE1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_09 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0LC_1RF0LC_1RG0RE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0RC_1LF0RC_1LG0LE_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LB1RC_1RG0LE_1LF0RA_0LD1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RB1LC_1LG0RE_1RF0LA_0RD1RF_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB1RB_0LD1RD_1LG0LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0LB1LB_0RD1LD_1RG0RC_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RG0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LG0RG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE1LG_1RF0LC_0RA1RB_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE1RG_1LF0RC_0LA1LB_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0RB1LF_1RG1RC_0LG1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_0LB1RF_1LG1LC_0RG1RC_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RG1LA_0LG1RB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LG1RA_0RG1LB_1RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1LB1LA_0LG1RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1RB1RA_0RG1LB_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RF1LA_0LG1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LF1RA_0RG1LB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RG1LA_0LG1RB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LG1RA_0RG1LB_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC0LE_1LD0RG_0LE1LA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC0RE_1RD0LG_0RE1RA_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_20 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_1RA0RE_0LC0RF_1RE0LD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_1LA0LE_0RC0LF_1LE0RD_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_21 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD0RE_1LA1RF_0RA0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD0LE_1RA1LF_0LA0LG_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_22 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_0LB1RG_1RA0RF_0RA1RE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_0RB1LG_1LA0LF_0LA1LE_0LD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_23 : ~halts (TM_from_str "1RB---_1LC1LC_0LD1LB_1RE0LC_0RD1RF_0RA1RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0RD1RB_1LE0RC_0LD1LF_0LA1LG_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2311_24 : ~halts (TM_from_str "1RB---_1LC1LD_1RG0RD_1RF0RE_1LF0LF_1LB1RC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LG0LD_1LF0LE_1RF0RF_1RB1LC_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
