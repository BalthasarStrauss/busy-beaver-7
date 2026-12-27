(* CTL7D_5711.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5711) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_00 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0RD_1LB0RE_1RD0LG_1LE0RA_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF0LD_1RB0LE_1LD0RG_1RE0LA_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_0RA0LG_0LC1LF_1RD0LG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0RD_0LA0RG_0RC1RF_1LD0RG_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RA1RF_1RA0LG_0RF0RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LA1LF_1LA0RG_0LF0LB_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB0RF_1RA1RE_1LD0LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0LB0LF_1LA1LE_1RD0RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1LA1RC_0LG1RF_1LE0RB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1RA1LC_0RG1LF_1RE0LB_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_05 : ~halts (TM_from_str "1RB---_1LC1LE_0RD0LB_0RF1RA_0LC0RD_0LB1RG_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LD0RB_0LF1LA_0RC0LD_0RB1LG_1LF0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_1LE0LC_1LB1LF_0RG0RA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RF1RD_1RE0RC_1RB1RF_0LG0LA_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_07 : ~halts (TM_from_str "1RB---_1LC1RD_0RA0LD_0LE0RG_1RC1LF_0RG1LF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LA0RD_0RE0LG_1LC1RF_0LG1RF_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RA0LD_0LC0RE_0LF1RA_1LG0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LA0RD_0RC0LE_0RF1LA_1RG0LA_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LD_0RE0LF_1RA1RF_1RA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD1RD_0LE0RF_1LA1LF_1LA0RG_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_10 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RB0LF_1RA1RF_1RA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG1RD_0LB0RF_1LA1LF_1LA0RG_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB0RG_0RD1LF_0LG1RD_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_0LB0LG_0LD1RF_0RG1LD_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1LA1RC_1LF0LC_1LA0LG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1RA1LC_1RF0RC_1RA0RG_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0RD_0RG1LE_0LF0LC_0LD0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0LD_0LG1RE_0RF0RC_0RD0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_14 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RB_1LE0RD_1LF1RD_0LD1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LB_1RE0LD_1RF1LD_0RD1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_1RF1LE_0RF0LG_0RC0RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LG_1LF1RE_0LF0RG_0LC0LB_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_16 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_1RB1LD_1RA1LF_0RC0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LB_1LB1RD_1LA1RF_0LC0RG_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_17 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE1LD_0LF0RC_1LA0LD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE1RD_0RF0LC_1RA0RD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_18 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RB_0RA0LE_0RD1LF_0LA0LB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LB_0LA0RE_0LD1RF_0RA0RB_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_19 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RA_1RB0LE_0LD0LF_1LG0RF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LA_1LB0RE_0RD0RF_1RG0LF_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_20 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LG_1LE0RB_1LF0RD_1LD0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1RG_1RE0LB_1RF0LD_1RD0LC_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0RB0LE_0LA1LF_1LG0LD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0LB0RE_0RA1RF_1RG0RD_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5711_22 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RE_0RG0LE_0LA1LB_0LG0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LE_0LG0RE_0RA1RB_0RG0RD_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5711_23 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RF1LE_1RB0LF_1RA0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LF1RE_1LB0RF_1LA0RG_0RE0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5711_24 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LG_1LE1LD_0RG0LF_0RA0LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1RG_1RE1RD_0LG0RF_0LA0RE_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
