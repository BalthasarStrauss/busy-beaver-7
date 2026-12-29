(* CTL7D_6715.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6715) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6715_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LD0LE_1RF1RC_0RE1RA_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RD0RE_1LF1LC_0LE1LA_0LB1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_01 : ~halts (TM_from_str "1RB---_0RC1LC_0LD1RE_1LB1LA_1RF0LB_0RG0LG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0RD1LE_1RB1RA_1LF0RB_0LG0RG_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_02 : ~halts (TM_from_str "1RB---_0RC1LC_0LD1RE_1LB1LA_1RF0LB_0RG0LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0RD1LE_1RB1RA_1LF0RB_0LG0RG_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_03 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RF_0LE1LG_1RF0LG_1LB0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LF_0RE1RG_1LF0RG_1RB0RB_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6715_04 : ~halts (TM_from_str "1RB---_0RC1LG_0RD1RA_1RE1RF_0LF0RC_1RA1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD1LA_1LE1LF_0RF0LC_1LA1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_05 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RG_1LF0RD_1LD0LF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LG_1RF0LD_1RD0RF_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_06 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RC_1RE0LC_1LF1RG_0RG0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LC_1LE0RC_1RF1LG_0LG0RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_07 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LG_0LD1RE_1LF1LG_0RE0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RG_0RD1LE_1RF1RG_0LE0RF_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LC_1LE0RG_0RD0LF_0LF1LC_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RC_1RE0LG_0LD0RF_0RF1RC_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6715_09 : ~halts (TM_from_str "1RB---_0RC1RE_0RD1RA_1RE1RF_0LF0RC_1RA1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD1LA_1LE1LF_0RF0LC_1LA1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6715_10 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RC_1LC1RE_1LF0LE_0RG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LC_1RC1LE_1RF0RE_0LG0RE_1LC1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6715_11 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RC_1RE0LC_1LF0LE_0RG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LC_1LE0RC_1RF0RE_0LG0RE_1LC1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_12 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LG_1LE1RC_0RF0LE_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RG_1RE1LC_0LF0RE_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_13 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LD_1LE0RG_0LC1LF_0RB0RD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RD_1RE0LG_0RC1RF_0LB0LD_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_14 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_1LE0LG_0LC0RB_1LD0RE_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_1RE0RG_0RC0LB_1RD0LE_0RF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_15 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LF_1LE0RA_1LB0LE_0RA0RC_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RF_1RE0LA_1RB0RE_0LA0LC_0LD0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6715_16 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LG_1RE1RB_1LF0LE_1RB1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RG_1LE1LB_1RF0RE_1LB1RD_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6715_17 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LF_0LD1LE_1LF0LE_1LA0RB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RF_0RD1RE_1RF0RE_1RA0LB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_18 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LG_1RE0RB_1LF0RE_0RD1LC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RG_1LE0LB_1RF0LE_0LD1RC_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_19 : ~halts (TM_from_str "1RB---_1LB1RC_0LE1RD_1LE0RC_0RD0LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RE1LD_1RE0LC_0LD0RF_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_20 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0RE1LB_1RF0RE_1RG0RC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RA_0LE1RB_1LF0LE_1LG0LC_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_21 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0RE1LB_1RF0RE_1RG0RE_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RA_0LE1RB_1LF0LE_1LG0LE_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_22 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_0LF0RE_0RD1RG_1LG1RA_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_0RF0LE_0LD1LG_1RG1LA_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_23 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_1LE0LD_0RB1RG_1RF0RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LF1RD_1RE0RD_0LB1LG_1LF0LG_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6715_24 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1RD_0RD0RE_1LF0LG_0LF0RB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RG1LD_0LD0LE_1RF0RG_0RF0LB_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
