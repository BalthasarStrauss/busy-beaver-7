(* CTL7D_3647.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3647) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3647_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RF0LD_1RE1LA_1LB1RF_0RG0RA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LF0RD_1LE1RA_1RB1LF_0LG0LA_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LF0RD_1LE0RF_0LB0LC_1RD0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RF0LD_1RE0LF_0RB0RC_1LD0RG_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LG_0RG0RF_1RB0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RG_0LG0LF_1LB0LA_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_03 : ~halts (TM_from_str "1RB---_0LC0RD_1RC0RD_1LE1RG_1LF0LF_0LC0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1LC0LD_1RE1LG_1RF0RF_0RC0RE_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_04 : ~halts (TM_from_str "1RB---_0LC1LB_0RC1LD_1RE0LG_1RF0RD_1RA1RE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0LC1RD_1LE0RG_1LF0LD_1LA1LE_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_05 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LC_0RG1LE_1RA0LF_1RD0LD_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RC_0LG1RE_1LA0RF_1LD0RD_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_06 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_1LB0RG_0RF0LG_0RA1RC_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_1RB0LG_0LF0RG_0LA1LC_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LC0RD_0RE1LD_0RB1LA_1RE1LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RC0LD_0LE1RD_0LB1RA_1LE1RG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1LE0RA_0RC0LD_0LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_1RE0LA_0LC0RD_0RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3647_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_0RE0RA_1LF1RG_1LG1LB_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_0LE0LA_1RF1LG_1RG1RB_1LE0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_10 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LF_1RE1RB_1LC0RF_1RG0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0RF_1LE1LB_1RC0LF_1LG0RG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_11 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_0RF0RC_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_0LF0LC_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3647_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RA_0RE0LG_1RF0LD_1RC0LF_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LA_0LE0RG_1LF0RD_1LC0RF_0RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LC0RD_1RA0LE_1RF0LD_1LE1RG_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RC0LD_1LA0RE_1LF0RD_1RE1LG_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3647_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0LD_1RB0LC_1RE1RC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_0RE0RD_1LB0RC_1LE1LC_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_15 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1LF_1RE0RD_1LE0LC_1LF0RB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1RF_1LE0LD_1RE0RC_1RF0LB_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_16 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RB_0LE0RF_1RG1LF_0LD1RD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LB_0RE0LF_1LG1RF_0RD1LD_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_17 : ~halts (TM_from_str "1RB---_0RC1RC_0RD1RE_1LE1RD_0RF0LG_1RA1LD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD1LE_1RE1LD_0LF0RG_1LA1RD_0RE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_18 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1LA_1RE0LG_1RF0RD_1LG0RB_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1RA_1LE0RG_1LF0LD_1RG0LB_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3647_19 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_1LE0RB_0LB0LF_1RA0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LG_1RE0LB_0RB0RF_1LA0RF_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_20 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1LG_1LE0RA_0LF0LE_0RB1RD_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1RG_1RE0LA_0RF0RE_0LB1LD_1LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_21 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RB_1LE1LF_1LF1LE_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LB_1RE1RF_1RF1RE_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_22 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LE_1LE1RA_0LF0LE_1LC0RD_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RE_1RE1LA_0RF0RE_1RC0LD_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_23 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1LG1RC_1LF1RG_0LB1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1RG1LC_1RF1LG_0RB1RF_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3647_24 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1RC_1LE1RG_1RF0LF_1LC0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1LC_1RE1LG_1LF0RF_1RC0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
