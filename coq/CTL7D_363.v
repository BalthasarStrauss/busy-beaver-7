(* CTL7D_363.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 363) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LC0RD_1RF0LE_1LD0LD_1RG0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RC0LD_1LF0RE_1RD0RD_1LG0LD_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RA_1LB0LE_0RG0LF_1LE0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LA_1RB0RE_0LG0RF_1RE0RG_0RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_02 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LG_1RF0LF_0RA0LE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LB_1RE0RG_1LF0RF_0LA0RE_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_03 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RD_0LE1LC_0RA0LF_1RG1LA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0LD_0RE1RC_0LA0RF_1LG1RA_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_363_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RG_1LE1LF_0LD0LG_1RE0LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LG_1RE1RF_0RD0RG_1LE0RF_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0RB1RE_0LC1LE_0LG0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0LB1LE_0RC1RE_0RG0LG_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1LE0LD_0LF1LF_1RG0LE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1RE0RD_0RF1RF_1LG0RE_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LE0LC_1RC0LD_1RG1RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RE0RC_1LC0RD_1LG1LA_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LF0LC_1RD0RA_0RG0LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RF0RC_1LD0LA_0LG0RD_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_1LE0LD_0LF1LG_0RG1RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_1RE0RD_0RF1RG_0LG1LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_0LG0LE_1RB1LF_0LA0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_0RG0RE_1LB1RF_0RA0RD_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_0LF1LE_1RA0LF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_1RE0RD_0RF1RE_1LA0RF_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_1LF0LE_1RB1LF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_1RE0RD_1RF0RE_1LB1RF_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_363_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RF1RE_1LC0LE_1LE0LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LF1LE_1RC0RE_1RE0RG_0LD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0LG0RE_1RE1LF_0LD0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0RG0LE_1LE1RF_0RD0RC_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1LE0LE_0LD0LF_1LA1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1RE0RE_0RD0RF_1RA1LB_0LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_363_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RD_0LA1LE_0LF1LC_1RG0LB_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LD_0RA1RE_0RF1RC_1LG0RB_0LB1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_18 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LE1RE_0LG1LF_1LC0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1RE1LE_0RG1RF_1RC0RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_0LE0LE_1RA0LF_0LC1RA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_0RE0RE_1LA0RF_0RC1LA_0LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LE1RD_0LG0LF_1RA1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1RE1LD_0RG0RF_1LA1RG_1LB0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_363_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LE0LE_0RF0LD_1LG1RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RE0RE_0LF0RD_1RG1LA_1LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_22 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LF1LC_0RB0LF_1LA1LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RF1RC_0LB0RF_1RA1RD_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_363_23 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LA1LE_1LD1LF_1LB0LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RA1RE_1RD1RF_1RB0RE_1LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_363_24 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1RE0RC_1LF1RG_1LC0LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1LE0LC_1RF1LG_1RC0RC_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
