(* CTL7D_898.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 898) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_898_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RG1LA_0LE1RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LG1RA_0RE1LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE0LB_0LF0LG_0RA0LF_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE0RB_0RF0RG_0LA0RF_0RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0RD_0RF1RE_1LF0RA_1LG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF0LD_0LF1LE_1RF0LA_1RG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_1RE0LE_0RA0LF_0LC1LF_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LB1RD_1LE0RE_0LA0RF_0RC1RF_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_04 : ~halts (TM_from_str "1RB---_1LC1LB_0LE0LD_1LC0LC_1RE0RF_1RG1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RE0RD_1RC0RC_1LE0LF_1LG1LF_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_898_05 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1RE1LE_1LB0RF_1RG1RC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LD0RB_1LE1RE_1RB0LF_1LG1LC_0LA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_06 : ~halts (TM_from_str "1RB---_1LC1LE_1RA1RD_1RE0LE_1RF0LD_1RG0RC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LA1LD_1LE0RE_1LF0RD_1LG0LC_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LB0LD_0LE1RA_1RF0LD_0RG0RE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RB0RD_0RE1LA_1LF0RD_0LG0LE_0LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_08 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LB_0RF1RE_1LB0LF_1RA1RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD1RB_0LF1LE_1RB0RF_1LA1LD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_09 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1RC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1LC_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_10 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LC0LF_1RB0RE_1LG1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_1RC0RF_1LB0LE_1RG1LF_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_11 : ~halts (TM_from_str "1RB---_1LC1RD_0RE1LA_0RC0RE_0RB0LF_1LG1LF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LE1RA_0LC0LE_0LB0RF_1RG1RF_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_12 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LB1LC_1RA0RF_1RG0RC_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_1RB1RC_1LA0LF_1LG0LC_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LA1LD_1LE1RD_1LF1LB_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RA1RD_1RE1LD_1RF1RB_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_14 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_0LE0LC_1RE0RB_0LG1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_0RE0RC_1LE0LB_0RG1LG_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_15 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0RE_1RF1LC_1RG1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0LE_1LF1RC_1LG1RF_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_16 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0LC_0LB0RC_1RG0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_1RC0RC_0RB0LC_1LG0LA_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_17 : ~halts (TM_from_str "1RB---_1LC1RG_0LE1RD_1LF0RB_1LA0LD_1LG1LD_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RE1LD_1RF0LB_1RA0RD_1RG1RD_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_18 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF0RB_1RE1RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF0LB_1LE1LC_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_19 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RF_0LB0LE_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LF_0RB0RE_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_20 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1LB0LE_1RE1LD_1RF1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1RB0RE_1LE1RD_1LF1LG_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_21 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF0LG_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_22 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_898_23 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RG_1LD1RE_1RF0LB_1RC1RF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LG_1RD1LE_1LF0RB_1LC1LF_0LB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_898_24 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_1RE1LD_1RA0LB_1LF1RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LF_1LE1RD_1LA0RB_1RF1LG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
