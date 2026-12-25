(* CTL7D_420.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 420) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1RE0LC_0RD1RB_1RG1LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1LE0RC_0LD1LB_1LG1RA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC1RG_1RA1LF_0RC0RE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_1RC1LG_1LA1RF_0LC0LE_0LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_02 : ~halts (TM_from_str "1RB---_1LC0RF_0RG0LD_1RE0LC_0LE1RA_1RG1RD_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG0RD_1LE0RC_0RE1LA_1LG1LD_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0LB1RB_0RB0LA_0LG0RG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0RB1LB_0LB0RA_0RG0LG_1LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_420_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1RE0RE_1RG0LB_0LG0RE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1LE0LE_1LG0RB_0RG0LE_1LA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_0LE1RA_0RG0RG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_0RE1LA_0LG0LG_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_0LE1RA_1RG1RD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_0RE1LA_1LG1LD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1RB1RA_1RG1RD_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1LB1LA_1LG1LD_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE0LB_0LF0LG_0RA0LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE0RB_0RF0RG_0LA0RF_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE0LB_0LF0LG_0RA1RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE0RB_0RF0RG_0LA1LB_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0LG_0LC0LE_0RG0RA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE0RG_0RC0RE_0LG0LA_0RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_1LF1RA_1RG1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_1RF1LA_1LG1LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_1RB1RA_1RG1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_1LB1LA_1LG1LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_0LF1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_0RF1LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LC_1RE0LB_0RF1RB_1RA1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RC_1LE0RB_0LF1LB_1LA1LD_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LF_0RE1RD_0LG0LC_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RF_0LE1LD_0RG0RC_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RB1LD_0LE0LC_1RF0LD_0RE1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LB1RD_0RE0RC_1LF0RD_0LE1LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_420_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LD_0RF1RE_1LG0RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RD_0LF1LE_1RG0LE_1LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_18 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD1RE_1LB0LF_0RA0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD1LE_1RB0RF_0LA0LG_1LF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_19 : ~halts (TM_from_str "1RB---_1LC1LB_0RE0LD_0LB0LD_1RA1RF_1RF0RG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LE0RD_0RB0RD_1LA1LF_1LF0LG_0RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_20 : ~halts (TM_from_str "1RB---_1LC1LB_0RG1LD_1LE0LD_1RE0RF_1LE0RB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LG1RD_1RE0RD_1LE0LF_1RE0LB_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_21 : ~halts (TM_from_str "1RB---_1LC1LB_1LE0RD_1RG1RC_1LF0LB_0LA1LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1RE0LD_1LG1LC_1RF0RB_0RA1RE_0LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_22 : ~halts (TM_from_str "1RB---_1LC1LC_0LD0LC_1RD1LE_1RF0LE_0RG0RD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0RD0RC_1LD1RE_1LF0RE_0LG0LD_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_23 : ~halts (TM_from_str "1RB---_1LC1LD_0RD0LB_1LE0LD_1RF1LC_1RG0RE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LD0RB_1RE0RD_1LF1RC_1LG0LE_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_420_24 : ~halts (TM_from_str "1RB---_1LC1LD_1LD1RB_1RE0LB_1RA0RF_1RG0RD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RD1LB_1LE0RB_1LA0LF_1LG0LD_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
