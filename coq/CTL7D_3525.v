(* CTL7D_3525.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3525) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1LD_0LC0RG_1LF1RB_1RD0LA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE1RD_0RC0LG_1RF1LB_1LD0RA_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_01 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_0RE0LC_1LB1RF_1RG0RC_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_0LE0RC_1RB1LF_1LG0LC_0RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_02 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1RE0LE_1LG0RF_1RE0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RC_1LE0RE_1RG0LF_1LE0LG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_03 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC1LC_1RF0RG_0RG1RA_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_1RC1RC_1LF0LG_0LG1LA_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_04 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_0LB1LE_1LD0LF_0RG0RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LE0RD_0RB1RE_1RD0RF_0LG0LA_1LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RG1LD_1RB0LE_1RC0LF_1RA0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LG1RD_1LB0RE_1LC0RF_1LA0RE_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_06 : ~halts (TM_from_str "1RB---_1LC0RE_0RG1LD_1RB0LE_1RC0LF_1RD0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LG1RD_1LB0RE_1LC0RF_1LD0RE_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RG_1RF1LC_0RA1LG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC0LG_1LF1RC_0LA1RG_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LC_1RE0RB_0LF1RF_1RA1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RC_1LE0LB_0RF1LF_1LA1RG_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE1LG_1RF0LC_0RA0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE1RG_1LF0RC_0LA0RF_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3525_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_1LE1RC_0LF0LG_0RA1RB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_1RE1LC_0RF0RG_0LA1LB_0RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1RB1RA_0RG1RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1LB1LA_0LG1LD_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LC_0LE1LF_1RC1RA_0RB0LD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RC_0RE1RF_1LC1LA_0LB0RD_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LD_1LE0LB_1RF0LF_0LD1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LD1RD_1RE0RB_1LF0RF_0RD1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE0RA_0LC0LB_1RB0RD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE0LA_0RC0RB_1LB0LD_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LB0LF_0LF0LG_1RF0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0RB0RF_0RF0RG_1LF0LG_1RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LE_0LE0RF_1RB1RA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB0RE_0RE0LF_1LB1LA_1LD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_17 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_1LB1RE_1RF0RD_0RG0RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RA0RB_1RB1LE_1LF0LD_0LG0LF_0RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_18 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0LB_1RE0LB_1RA0RF_1RG0RD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RD0RB_1LE0RB_1LA0LF_1LG0LD_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_19 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_0LB1LE_1RF0RC_0RG1RC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0RD_0RB1RE_1LF0LC_0LG1LC_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_20 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1LA0RG_0LD1RF_1RE0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD0RB_1RA0LG_0RD1LF_1LE0LG_1RB1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_21 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LC_0LE1LD_1RF0RF_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD0RC_0RE1RD_1LF0LF_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_22 : ~halts (TM_from_str "1RB---_1LC1LE_1RB1LD_1LC0LF_0RA1RE_0LC1LG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LB1RD_1RC0RF_0LA1LE_0RC1RG_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_23 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RC1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LC1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3525_24 : ~halts (TM_from_str "1RB---_1LC1LF_1RD1LB_0RF0RE_1RA1RD_1LG0LC_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD1RB_0LF0LE_1LA1LD_1RG0RC_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
