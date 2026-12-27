(* CTL7D_3289.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3289) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_00 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0LF_1RE0RC_1RF0RA_1LC0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1LD0RF_1LE0LC_1LF0LA_1RC0RG_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3289_01 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LC_1LE0RA_1RG0LF_1LC0LG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RC_1RE0LA_1LG0RF_1RC0RG_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_02 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1RE0LE_1RF0LC_1LG0LB_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1LE0RE_1LF0RC_1RG0RB_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_03 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LC_1LE1RF_1LC1LE_1RA0RG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RC_1RE1LF_1RC1RE_1LA0LG_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_04 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RB_1LE0LF_0RB1LD_1LA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LB_1RE0RF_0LB1RD_1RA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_05 : ~halts (TM_from_str "1RB---_0RC1RD_0LD1RF_1LE0LB_1RA0LE_0RG0RF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0RD1LF_1RE0RB_1LA0RE_0LG0LF_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_06 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RA_1LE1RG_1RF1LF_1RB0LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LA_1RE1LG_1LF1RF_1LB0RE_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_07 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RB_0RE0RG_1LF0LA_0LG0LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LB_0LE0LG_1RF0RA_0RG0RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3289_08 : ~halts (TM_from_str "1RB---_0RC1RG_1LC1RD_1RF0LE_1RB0LD_1RB1RA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RC1LD_1LF0RE_1LB0RD_1LB1LA_0LE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_09 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_1LE0RF_1LB1LF_1LC0LE_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_1RE0LF_1RB1RF_1RC0RE_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_10 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_0RF0RE_1RD0LC_1LB1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_0LF0LE_1LD0RC_1RB1LG_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LB_1LF0RE_1RD0RG_1LB1LF_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RA0RB_1RF0LE_1LD0LG_1RB1RF_0RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_12 : ~halts (TM_from_str "1RB---_1LC0LE_0LD1LC_0RA0LG_0RA1RF_1RE1RB_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD1RC_0LA0RG_0LA1LF_1LE1LB_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LC_1RE0RC_1LB1RG_1LB0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD1RC_1LE0LC_1RB1LG_1RB0RF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LC1LA_1RF0RC_1LB0RC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RC1RA_1LF0LC_1RB0LC_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_15 : ~halts (TM_from_str "1RB---_1LC0RA_1LE1RD_1RG1RC_1LF0LF_1RB0LE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE1LD_1LG1LC_1RF0RF_1LB0RE_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3289_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0RD_0LF1LA_0RA1LD_1RB0LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RE0LD_0RF1RA_0LA1RD_1LB0RG_0RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_17 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LC_1RE0LB_1RG0RF_0RA0RD_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RC_1LE0RB_1LG0LF_0LA0LD_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_18 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0RF_1RF0LC_1RG0RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0LF_1LF0RC_1LG0LE_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_19 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_0LE1RE_0RB1RB_1LG0LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_0RE1LE_0LB1LB_1RG0RC_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_20 : ~halts (TM_from_str "1RB---_1LC0RD_1RE1LD_1LC0LE_1RG0RF_1RC1RE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE1RD_1RC0RE_1LG0LF_1LC1LE_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_21 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_1RG1LF_0RG0LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_1LG1RF_0LG0RB_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_22 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RA0LG_1LC1RG_0LG0RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF0RD_1LA0RG_1RC1LG_0RG0LB_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1RG_0RD0RF_1RB1LA_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1LG_0LD0LF_1LB1RA_0RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3289_24 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1LA0LB_1LA1RF_1LC1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1RA0RB_1RA1LF_1RC1LG_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
