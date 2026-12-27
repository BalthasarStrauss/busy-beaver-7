(* CTL7D_3179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RE0LA_1LG1RF_0RB0RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LE0RA_1RG1LF_0LB0LG_1LF0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_1RE0RA_1LF0LC_0RG0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RE0LD_1LE0LA_1RF0RC_0LG0RE_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_02 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE1RF_1RA0RB_0RG0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE1LF_1LA0LB_0LG0RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LF0LD_1LE1LC_0LF0RG_0LG0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RF0RD_1RE1RC_0RF0LG_0RG0LD_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_04 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0LG_1LE0LB_0RF0LB_1RA1RE_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0RG_1RE0RB_0LF0RB_1LA1LE_1LE1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_05 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LF_1RE0LA_1LF0RB_1LC0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RF_1LE0RA_1RF0LB_1RC0RG_1RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_06 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RF_1LG0RB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LF_1RG0LB_1RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1LE0RA_0RF0LD_1RE0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_1RE0LA_0LF0RD_1LE0RG_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_08 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LE_1LD0RC_0LF1LE_0LG1RF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RE_1RD0LC_0RF1RE_0RG1LF_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3179_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LB0LD_1RB1LF_0LD0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RB0RD_1LB1RF_0RD0RG_1RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_10 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LE_1LE1LA_1LF0LD_0RG0LE_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RE_1RE1RA_1RF0RD_0LG0RE_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RD_1LE0LD_1LF0LC_1RB1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LD_1RE0RD_1RF0RC_1LB1LG_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1RE0LD_1RA1LF_1RD1LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LF_1LE0RD_1LA1RF_1LD1RF_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_13 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_0LB1RF_1LF0LC_0RD1RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_0RB1LF_1RF0RC_0LD1LB_1RE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB0LB_1LB1LC_0RA1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LF_1RB0RB_1RB1RC_0LA1LG_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_15 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LF_1RE0LA_0LB0RG_1LC0LD_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RF_1LE0RA_0RB0LG_1RC0RD_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_16 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_1LE1LB_1LB0LE_1RE0RA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LF_1RE1RB_1RB0RE_1LE0LA_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_17 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LC_1LE1RF_1LC1LE_1RA0RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RC_1RE1LF_1RC1RE_1LA0LG_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_18 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_0LE0LF_1RB1RC_1RA1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_0RE0RF_1LB1LC_1LA1RG_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_19 : ~halts (TM_from_str "1RB---_1LB1RC_1LG1RD_1LE1RB_1LF0LE_1LG1LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RG1LD_1RE1LB_1RF0RE_1RG1RF_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_20 : ~halts (TM_from_str "1RB---_1LC0LB_0LA0LD_1RE1LC_1RF0RG_1LG1RD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RA0RD_1LE1RC_1LF0LG_1RG1LD_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_21 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0LD_0LE0LC_1RA1LD_0RA1RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF0RD_0RE0RC_1LA1RD_0LA1LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_22 : ~halts (TM_from_str "1RB---_1LC0RA_0RE0LD_0LC0LB_1RF1RE_1RG0RB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LE0RD_0RC0RB_1LF1LE_1LG0LB_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_23 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0RD_1LF0RG_1RG0LB_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE0RD_1RC0LD_1RF0LG_1LG0RB_0LE1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3179_24 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1RC_1LE0RF_1LF0LE_0LG0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD1LC_1RE0LF_1RF0RE_0RG0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
