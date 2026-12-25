(* CTL7D_837.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 837) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RD_1LE1RA_1RG0LF_1RE0LE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LD_1RE1LA_1LG0RF_1LE0RE_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_837_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_1LE0RB_0RF0LE_0LG1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LG_1RE0LB_0LF0RE_0RG1RD_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_837_02 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1LC_1LE0RA_1LF0LE_0RB1RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1RC_1RE0LA_1RF0RE_0LB1LG_1LF1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_03 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RG_1LE0RF_1RA0LE_1RD1LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1LG_1RE0LF_1LA0RE_1LD1RC_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RE0RC_1RF1RE_1RA0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RB_0LE0LC_1LF1LE_1LA0RG_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_05 : ~halts (TM_from_str "1RB---_1LC0LE_0RB1RD_1LB1RD_1RF0LD_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LB1LD_1RB1LD_1LF0RD_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RG0RE_1RF1RA_1RB0LG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_1LG0LE_1LF1LA_1LB0RG_1RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1LE0LE_1RF0LF_0RB1RA_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LG0RD_1RE0RE_1LF0RF_0LB1LA_0LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_08 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LB_0RE0LC_1LA1RF_0RB0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RB_0LE0RC_1RA1LF_0LB0LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE1RG_1RF0LC_0RA1RB_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE1LG_1LF0RC_0LA1LB_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0RG_0LF0LC_0RA1RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0LG_0RF0RC_0LA1LB_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1RE0LF_1RB0RF_1RC0LD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1LE0RF_1LB0LF_1LC0RD_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1RC_1LE1RA_1RG0LF_1RE0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD1LC_1RE1LA_1LG0RF_1LE0RE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_837_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RE1RD_1LB0LD_0RB1RF_0RD1RC_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE1LD_1RB0RD_0LB1LF_0LD1LC_1LA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_14 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LC_1RA0LE_0LF0LC_1RF0RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RA0RC_1LA0RE_0RF0RC_1LF0LG_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_15 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0LB_1RE0LB_0RA0RF_1RG0RD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RD0RB_1LE0RB_0LA0LF_1LG0LD_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_16 : ~halts (TM_from_str "1RB---_1LC1LE_1LF1RD_0RE0LE_1RA0RF_1RC0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RF1LD_0LE0RE_1LA0LF_1LC0RG_0LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_17 : ~halts (TM_from_str "1RB---_1LC1RB_1LD1RD_0LF0RE_0RB0LE_1LG0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD1LD_0RF0LE_0LB0RE_1RG0RC_1LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_18 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1LB1LD_0RF0RG_1RA1RE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_1RB1RD_0LF0LG_1LA1LE_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_837_19 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_1RD0RF_0RE0LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_1LD0LF_0LE0RE_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_20 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB1LG_1RG0RF_0RB1RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB1RG_1LG0LF_0LB1LA_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_21 : ~halts (TM_from_str "1RB---_1LC1RD_1RD0LB_0RE0RC_1RF0RB_0LG1LF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LD0RB_0LE0LC_1LF0LB_0RG1RF_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0LD_1RE0LE_0RB0LG_0RG0RB_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RF0RD_1LE0RE_0LB0RG_0LG0LB_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_23 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1LE1LD_0RB0LE_0RG1RB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0LD_1RE1RD_0LB0RE_0LG1LB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_837_24 : ~halts (TM_from_str "1RB---_1LC1RF_1LG1LD_1RE0LG_0RG1RB_1RA0LD_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG1RD_1LE0RG_0LG1LB_1LA0RD_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
