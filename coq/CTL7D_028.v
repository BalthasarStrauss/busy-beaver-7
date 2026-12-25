(* CTL7D_028.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 28) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0RE1LF_1LC1RA_1LG0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0LE1RF_1RC1LA_1RG0RC_1LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_01 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0LC_1LE1RF_0RC0LB_0RG0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0RC_1RE1LF_0LC0RB_0LG0LA_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_02 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LB1RG_0RE0LF_1LC1LA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD1RE_1RB1LG_0LE0RF_1RC1RA_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_028_03 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_028_04 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LF_1LE1RG_1LF0LC_1RB0LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD0RF_1RE1LG_1RF0RC_1LB0RB_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_05 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RA_0RE0LD_0LF1RG_0LG1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LA_0LE0RD_0RF1LG_0RG1RE_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RD_0RE0LG_1LA0RA_0LB0LF_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LD_0LE0RG_1RA0LA_0RB0RF_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RD_0RE0LG_1LA0RA_0LB0LF_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LD_0LE0RG_1RA0LA_0RB0RF_0RE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_08 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_09 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RC_1LE0RB_1LA1LF_0LC0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LC_1RE0LB_1RA1RF_0RC0RG_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_10 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LB_1LE1RC_0LF0LE_1RB0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RB_1RE1LC_0RF0RE_1LB0RG_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_11 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LB_0LE0LF_0RA0RF_1LG0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RB_0RE0RF_0LA0LF_1RG0LB_0RD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_0RE1RF_1LC1RC_1RE0RB_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RG_0LE1LF_1RC1LC_1LE0LB_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_13 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RB_0LE0LF_0RA0RF_1LG0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LB_0RE0RF_0LA0LF_1RG0LB_0RD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_028_14 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RG_0LE0LE_1LF0RC_0LA1LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LG_0RE0RE_1RF0LC_0RA1RC_1LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_028_15 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RG_1RD0LE_1LF1RC_1LA1LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LG_1LD0RE_1RF1LC_1RA1RC_1LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_16 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_0RB1LE_0LG1RF_0RE0RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LA_0LB1RE_0RG1LF_0LE0LE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_0RB1LE_0LG1RF_1LB0RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LA_0LB1RE_0RG1LF_1RB0LE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_18 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_0RE0LD_0LF1RG_0LG1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_0LE0RD_0RF1LG_0RG1RE_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_19 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_0LC0LE_0RF1RA_1LD0RF_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LG_0RC0RE_0LF1LA_1RD0LF_0LC0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_20 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LG_1RB1LD_0RG1LF_0RA0LC_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RG_1LB1RD_0LG1RF_0LA0RC_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_21 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RA_1LE1LF_0RB0LD_1LG0LD_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LA_1RE1RF_0LB0RD_1RG0RD_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_22 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RA_1LE1LF_0RB0LD_1LG0LD_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD1LA_1RE1RF_0LB0RD_1RG0RD_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_23 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LE_0LE1LD_1RB0RC_0RA0RG_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RE_0RE1RD_1LB0LC_0LA0LG_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_028_24 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
