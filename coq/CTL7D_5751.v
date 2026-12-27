(* CTL7D_5751.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5751) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LB_0RE1RE_1LG1RF_1LF0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD1RB_0LE1LE_1RG1LF_1RF0LD_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_01 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0LD_0LE0RC_1LC0LD_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LF0RD_0RE0LC_1RC0RD_0LG1LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1RE_0RA1LC_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1LE_0LA1RC_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0LB0RA_0RG1LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0RB0LA_0LG1RE_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0LB0RA_0RG1LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0RB0LA_0LG1RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_05 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RC_1LB1LF_0RB0LA_1LG0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LC_1RB1RF_0LB0RA_1RG0RD_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_06 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_0RE1LF_1LC---_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_0LE1RF_1RC---_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_07 : ~halts (TM_from_str "1RB---_0RC0RD_0RD1LF_1RE0RB_1LF0LE_1LD1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0LD1RF_1LE0LB_1RF0RE_1RD1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LC1LA_1LF0RB_0LF0RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RC1RA_1RF0LB_0RF0LG_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_09 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LE_1LE0RB_1LF0RA_0LG1RD_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RE_1RE0LB_1RF0LA_0RG1LD_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0RB_0LE0RA_1LF1LA_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0LB_0RE0LA_1RF1RA_0LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_11 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RC_1LE0RD_0LF1LF_0LC1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LC_1RE0LD_0RF1RF_0RC1RG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_12 : ~halts (TM_from_str "1RB---_0RC1LF_1LB1RD_0RE1RC_1LF0RD_0LG0LB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RB1LD_0LE1LC_1RF0LD_0RG0RB_1RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LE_1LE1RD_0RG0LF_1RC0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RE_1RE1LD_0LG0RF_1LC0RE_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_14 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RB_1LE0LC_1LF1RC_1LD1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LB_1RE0RC_1RF1LC_1RD1RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_15 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LD_1LE0LB_0RB0LC_1RD0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RD_1RE0RB_0LB0RC_1LD0LG_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_16 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LD_1LE0LB_0RB0LC_1RD0RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RD_1RE0RB_0LB0RC_1LD0LG_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_17 : ~halts (TM_from_str "1RB---_1LB1RC_1LG0RD_0RE0LB_1LF0RC_1LE0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RG0LD_0LE0RB_1RF0LC_1RE0RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_18 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LA_1RF0RC_1LC0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_0RB0RA_1LF0LC_1RC0LG_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5751_19 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_0RE0RB_1RF0RB_1RA0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RE0RD_0LE0LB_1LF0LB_1LA0LG_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5751_20 : ~halts (TM_from_str "1RB---_1LC0LC_1RE0LD_1LC0RB_0RE0RF_1LG0RA_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LE0RD_1RC0LB_0LE0LF_1RG0LA_0RG1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_21 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0LC_1RE0RF_1LD1RG_0LB0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD0RC_1LE0LF_1RD1LG_0RB0LE_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_22 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RF0RF_0RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LF0LF_0LG---_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_23 : ~halts (TM_from_str "1RB---_1LC0LF_1LG1RD_1RC1RE_1LB0RA_1RG0LB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RG1LD_1LC1LE_1RB0LA_1LG0RB_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5751_24 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_1RA0LG_0LC1LF_0RA0RC_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0RD_1LA0RG_0RC1RF_0LA0LC_1LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
