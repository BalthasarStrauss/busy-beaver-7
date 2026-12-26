(* CTL7D_1497.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_00 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RA_1RE0RC_1LB0LE_1RE0LG_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LA_1LE0LC_1RB0RE_1LE0RG_1LG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_01 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RA_1LE0LD_1RF0LD_1RB0RE_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LA_1RE0RD_1LF0RD_1LB0LE_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_02 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1RE1LG_1LF1RA_1RC0LD_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1LE1RG_1RF1LA_1LC0RD_0RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_03 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LG_1RE0RD_1LF1RD_1LG0LF_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RG_1LE0LD_1RF1LD_1RG0RF_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_04 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_0RE0LB_1LE1RF_1RG0LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_0LE0RB_1RE1LF_1LG0RC_1LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_05 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LF_0RE0RF_1LF0RG_1LC0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RF_0LE0LF_1RF0LG_1RC0RC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_06 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RE_0LE1RG_0LA0LF_1RA1LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LE_0RE1LG_0RA0RF_1LA1RG_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_07 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RB_0LE1RB_1LA0LG_1LE1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LB_0RE1LB_1RA0RG_1RE1LC_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_08 : ~halts (TM_from_str "1RB---_1LB0RC_1RD1LC_1RE1RE_1LF0RB_1LA1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1LD1RC_1LE1LE_1RF0LB_1RA1RG_0RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_09 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0LB_0RE0RA_1RF0RC_1RB0RG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD0RB_0LE0LA_1LF0LC_1LB0LG_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1497_10 : ~halts (TM_from_str "1RB---_1LC0LC_1LD0LD_0LE1RB_0RF0RA_0RG1RE_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RD0RD_0RE1LB_0LF0LA_0LG1LE_0RB1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1497_11 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1RD_1LE0LD_0LF1RG_1LA1LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1LD_1RE0RD_0RF1LG_1RA1RD_0LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1497_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LC_1RF0LD_0LB1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RC_1LF0RD_0RB1LG_1LA0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_13 : ~halts (TM_from_str "1RB---_1LC0RB_1LB1RD_1RE1RD_1LF0RG_1LD0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RB1LD_1LE1LD_1RF0LG_1RD0RF_1LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_0LD1RE_1LF1RG_1RA0LF_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_0RD1LE_1RF1LG_1LA0RF_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_15 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RA0LG_1LC1RG_0LG0RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF0RD_1LA0RG_1RC1LG_0RG0LE_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_16 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_1RE0LG_1LF0RC_0LA1LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_1LE0RG_1RF0LC_0RA1RG_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_17 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_0RE0LF_1RA0LF_1RC0LE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_0LE0RF_1LA0RF_1LC0RE_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_18 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_0RE0LE_0LC1LA_0RG0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_0LE0RE_0RC1RA_0LG0LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_19 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LG_0RG0RB_0LA1RE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RG_0LG0LB_0RA1LE_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_20 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_1LG1LE_1RF0LF_0RA0RC_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_1RG1RE_1LF0RF_0LA0LC_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RG1LA_0LG1LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LG1RA_0RG1RE_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RG1LA_0LG1RB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LG1RA_0RG1LB_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_23 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_0LE1RA_1RG1RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_0RE1LA_1LG1LD_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1497_24 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD0RE_1RA1RF_---1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD0LE_1LA1LF_---1LG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
