(* CTL7D_212.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 212) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_212_00 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_212_01 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_212_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_0LF1LE_0RG0LD_1RA0RF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_0RF1RE_0LG0RD_1LA0LF_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_04 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RF0LE_0LC0LD_0RA0RG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1LF0RE_0RC0RD_0LA0LG_1RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_05 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RE0RD_0LF0RA_0LG1LF_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RE_1LE0LD_0RF0LA_0RG1RF_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_06 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LF_0LG1RB_0RF0RC_0LC1RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RF_0RG1LB_0LF0LC_0RC1LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_07 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LG_1RB0LE_1RG1LF_0RG0LF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RG_1LB0RE_1LG1RF_0LG0RF_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_08 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_0RG0LE_1RB0LF_1LE1LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LD_0LG0RE_1LB0RF_1RE1RC_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_09 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_1RA0LE_1RB0LF_0LB0LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LD_1LA0RE_1LB0RF_0RB0RG_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_212_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_1RG1LE_1LG1RF_1RA0LC_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LD_1LG1RE_1RG1LF_1LA0RC_0RF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_11 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LB1LE_1RG0LC_1LC1RB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RB1RE_1LG0RC_1RC1LB_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_212_12 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_1RE0LD_1LF1LB_0RG0LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_1LE0RD_1RF1RB_0LG0RF_1LB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_13 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RB_1RB0LE_1RG1LF_0RG0LF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LB_1LB0RE_1LG1RF_0LG0RF_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_14 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LE_1LC0RA_1RF0LC_0RG1RA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RE_1RC0LA_1LF0RC_0LG1LA_0RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_15 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RD_1LB0LF_1RC1LD_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LD_1RB0RF_1LC1RD_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_16 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RD_1LE0LF_1RC1LE_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LD_1RE0RF_1LC1RE_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_17 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LD_0LE0RA_1LC1RG_1RG0LE_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RD_0RE0LA_1RC1LG_1LG0RE_1RF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_18 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RB_0LE0LG_1LB0RC_0LC1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LB_0RE0RG_1RB0LC_0RC1LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_19 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LF_1LE0LE_0LF0LB_1RG0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD1RF_1RE0RE_0RF0RB_1LG0RD_1LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_20 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RB_1LD0LE_0RA0LF_1RE0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LB_1RD0RE_0LA0RF_1LE0RG_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_212_21 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RG_1RE0LF_1LF0LC_1LD0LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LG_1LE0RF_1RF0RC_1RD0RE_0LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_22 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0LE1LD_0RA0LE_1RE0RG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0RE1RD_0LA0RE_1LE0LG_0LD1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0RB0LE_1LG0LF_1RD0RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0LB0RE_1RG0RF_1LD0LA_0LC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_212_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LB0LE_0RA0LD_0LE0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RB0RE_0LA0RD_0RE0RG_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
