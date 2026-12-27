(* CTL7D_2591.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2591) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_00 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0LG_1RD0RE_0RF1RC_1LA0RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD0RG_1LD0LE_0LF1LC_1RA0LB_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_01 : ~halts (TM_from_str "1RB---_1LC0LA_1LG0LD_1LE0RE_0RF0LB_1RD1LF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1RG0RD_1RE0LE_0LF0RB_1LD1RF_1RD1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_02 : ~halts (TM_from_str "1RB---_1LC0LB_0LA0LD_1RE1LC_1RF0RG_1LB1RD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RA0RD_1LE1RC_1LF0LG_1RB1LD_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2591_03 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LB_1LE1LA_1RF1RG_1LD0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RB_1RE1RA_1LF1LG_1RD0LE_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_04 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LB_0LF0RE_1RD0RG_1LB1LF_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RA0RB_0RF0LE_1LD0LG_1RB1RF_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LE1LD_1LE1LC_1RF1LB_0RG0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RE1RD_1RE1RC_1LF1RB_0LG0RD_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_06 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LG_0LC1RF_0RD0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RG_0RC1LF_0LD0LF_1LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1LC0LF_1RF1LA_1LD0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_1RC0RF_1LF1RA_1RD0LG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LC1LD_0LE1LD_1RF0LG_0RB0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC1RD_0RE1RD_1LF0RG_0LB0LG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LD_0LE1LD_1RF0LG_0RB0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RD_0RE1RD_1LF0RG_0LB0LG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0RF_1LF1RC_0LG1RB_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0LF_1RF1LC_0RG1LB_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0LG_0LF0LC_0RA1RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0RG_0RF0RC_0LA1LB_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0RG_0LF0LC_0RA0LF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0LG_0RF0RC_0LA0RF_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1RE0LE_0RB0LG_0LD1LF_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1LE0RE_0LB0RG_0RD1RF_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LB_0RF1LE_0LC1LA_1LF1RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RB_0LF1RE_0RC1RA_1RF1LD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_0RE0LE_0LF0LE_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_0LE0RE_0RF0RE_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_1LG0RE_1LF1RA_0LD0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_1RG0LE_1RF1LA_0RD0RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_17 : ~halts (TM_from_str "1RB---_1LC1LB_0LE1LD_1LC0LD_0RF1RF_1RG1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RE1RD_1RC0RD_0LF1LF_1LG1LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_18 : ~halts (TM_from_str "1RB---_1LC1LD_1LE0LD_0RA0RE_1RD1RF_1LG1RB_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RE0RD_0LA0LE_1LD1LF_1RG1LB_0RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_19 : ~halts (TM_from_str "1RB---_1LC1LF_0RD1RC_1LE1RG_0LB1LF_0LG0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0LD1LC_1RE1LG_0RB1RF_0RG0RE_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_20 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1RC0LE_1LD0RG_0RC1LA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF0LD_1LC0RE_1RD0LG_0LC1RA_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_21 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1LD_1LB1RF_0RC1RD_1RA0LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE1RD_1RB1LF_0LC1LD_1LA0RG_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_22 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF1RA_1RF1LD_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0LD_0RG0LB_0RF1LA_1LF1RD_0RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_23 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE0LF_1RA1RB_1LD1LD_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LG0RD_0RE0RF_1LA1LB_1RD1RD_0LE0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2591_24 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LA0LG_1RA0RF_1RC1RF_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_1RA0RG_1LA0LF_1LC1LF_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
