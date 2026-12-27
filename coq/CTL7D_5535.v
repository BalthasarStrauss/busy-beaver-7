(* CTL7D_5535.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5535) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_00 : ~halts (TM_from_str "1RB---_0LC0RF_0LG1LD_0RE1LB_1RF1RF_1LG1RE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RG1RD_0LE1RB_1LF1LF_1RG1LE_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RE_1LB0LD_1RF1RA_0RG1RE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0LE_1RB0RD_1LF1LA_0LG1LE_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LF_0LE0RE_0RA0LC_1RG1LB_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RF_0RE0LE_0LA0RC_1LG1RB_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LB0LA_0LD0RE_0RG1RC_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RB0RA_0RD0LE_0LG1LC_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_0LE0LG_0LA1LF_1LB0LD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LC_0RE0RG_0RA1RF_1RB0RD_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RC_1LA0RA_0LF0LG_1LG1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD1LC_1RA0LA_0RF0RG_1RG1LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1LC0LF_0RB0LC_0LG0RA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1RC0RF_0LB0RC_0RG0LA_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RA_0LD1RE_0LC0RG_1LF0RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LA_0RD1LE_0RC0LG_1RF0LE_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LF_1LE0LE_1LG0LA_1LC0LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RF_1RE0RE_1RG0RA_1RC0RD_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RF_0RF0LC_0RB0LC_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0LF_0LF0RC_0LB0RC_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0LG_0RE1LC_0RF1RE_1LA0LD_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RD0RG_0LE1RC_0LF1LE_1RA0RD_1LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5535_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RA_0LB0LC_1RF0LG_1LG1RE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LA_0RB0RC_1LF0RG_1RG1LE_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_12 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0RE1LD_1LA1LB_1RC0LE_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0LE1RD_1RA1RB_1LC0RE_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_13 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RE_1LE1LF_1RC1RE_1RA0LF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LE_1RE1RF_1LC1LE_1LA0RF_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_14 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LD_1LE0LB_0RB0LC_1RD0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RD_1RE0RB_0LB0RC_1LD0LG_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_15 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LF_1LE1LG_1RF0RF_1RA0LD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RF_1RE1RG_1LF0LF_1LA0RD_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_16 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_1LE0RG_0RD1LF_0LE0LF_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_1RE0LG_0LD1RF_0RE0RF_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_17 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_1LB0RF_1RD1LF_1RG0RF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RE0RD_1RB0LF_1LD1RF_1LG0LF_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_18 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0LD_1LE0RD_1RF0LF_0LB0RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RA0RD_1RE0LD_1LF0RF_0RB0LG_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_19 : ~halts (TM_from_str "1RB---_1LC0LE_1LG0RD_1LE1RD_1RG1LF_0LA1LB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RG0LD_1RE1LD_1LG1RF_0RA1RB_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_20 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_0RE1RD_0LA0LC_1LG1LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_0LE1LD_0RA0RC_1RG1RE_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_21 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_0RE1RD_0LA0LC_1RF0LG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_0LE1LD_0RA0RC_1LF0RG_1RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_22 : ~halts (TM_from_str "1RB---_1LC0LG_1RG1LD_0RE0LB_1RF1RE_1RB0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LG1RD_0LE0RB_1LF1LE_1LB0LG_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_23 : ~halts (TM_from_str "1RB---_1LC0RB_0RE0LD_1RA1LE_0RF0LF_1RG0LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LE0RD_1LA1RE_0LF0RF_1LG0RC_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5535_24 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_1RE1LE_1LB0LG_0RB1RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LF0RD_1LE1RE_1RB0RG_0LB1LB_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
