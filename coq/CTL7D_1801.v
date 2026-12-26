(* CTL7D_1801.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1801) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0LB0LG_0RF0RC_1LC0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_0RB0RG_0LF0LC_1RC0LA_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_01 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1RC_1LE0RF_1RG0LB_1RG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD1LC_1RE0LF_1LG0RB_1LG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_02 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC0LC_1LG1RF_1RG0RA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RC0RC_1RG1LF_1LG0LA_0LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1801_03 : ~halts (TM_from_str "1RB---_1LC0LG_0RD1RC_0RE1RE_1RF0RG_1LB0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LD1LC_0LE1LE_1LF0LG_1RB0LA_1RB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LC_1RE0LE_1LB1RF_0RC1RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD1RC_1LE0RE_1RB1LF_0LC1LA_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_05 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_1LE0RG_1RB0LF_1LE0LE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD1LC_1RE0LG_1LB0RF_1RE0RE_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0LE0LB_1LB1RB_0RG0LB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_0RE0RB_1RB1LB_0LG0RB_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LD_0LE0LC_1RF0RG_0RG1RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RD_0RE0RC_1LF0LG_0LG1LA_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RE1LD_1RE0RG_1RF0LF_1RB1RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE1RD_1LE0LG_1LF0RF_1LB1LA_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_0LE1LB_0RA0RF_0LG1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_0RE1RB_0LA0LF_0RG1LG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE1LD_0RA0LF_0RA0LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LE1RD_0LA0RF_0LA0RG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB1RB_1LC1RD_1LG0LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0LB1LB_1RC1LD_1RG0RC_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0RB0LG_1LD1LC_1RA1RD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0LB0RG_1RD1RC_1LA1LD_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_0LE1RA_0RG1RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_0RE1LA_0LG1LD_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RB0LC_1RG1RB_1RE1RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0LB0RC_1LG1LB_1LE1LE_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1LD_0LB0RA_0LE1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE1RD_0RB0LA_0RE1LG_0LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE0RB_1RA0LF_0LB0LF_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE0LB_1LA0RF_0RB0RF_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_17 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LE1LB_1RC1LG_0RA1RE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_1RE1RB_1LC1RG_0LA1LE_1LB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_18 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_0RF1RE_0RC0LG_1RA1LC_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RB_0LF1LE_0LC0RG_1LA1RC_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_19 : ~halts (TM_from_str "1RB---_1LC1LE_1RD1LB_1RE0LD_1RF0LC_1RG0RE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD1RB_1LE0RD_1LF0RC_1LG0LE_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_20 : ~halts (TM_from_str "1RB---_1LC1LF_0LD1RD_0RG1RE_1LB0RC_1RG0LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RD1LD_0LG1LE_1RB0LC_1LG0RB_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_21 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_1LB0LD_0RA1RE_0LD0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LE1RD_1RB0RD_0LA1LE_0RD0LG_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_0RA0LG_0RA1RF_1LF1RB_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RC_0LA0RG_0LA1LF_1RF1LB_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1801_23 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1LC_0RB0LG_1RB0RF_0RA0LF_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD1RC_0LB0RG_1LB0LF_0LA0RF_0RC1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1801_24 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LD_1RE0LG_0RG1RB_1RA0LD_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RD_1LE0RG_0LG1LB_1LA0RD_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
