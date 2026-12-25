(* CTL7D_057.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 57) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_1LB1LD_1RB1RF_0RG1RB_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_1RB1RD_1LB1LF_0LG1LB_1RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RE1LD_0LB1LA_0RF1RE_1RG1LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE1RD_0RB1RA_0LF1LE_1LG1RA_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_02 : ~halts (TM_from_str "1RB---_1LC1LD_0LD1LC_1RA1RE_1RG0RF_0RC1RD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RD1RC_1LA1LE_1LG0LF_0LC1LD_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_03 : ~halts (TM_from_str "1RB---_1LC1LD_0RF1RD_0RC0LE_1LG1LB_1LF1RC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF1LD_0LC0RE_1RG1RB_1RF1LC_0RA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_04 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_1LE1RC_1RF1RA_1LC0RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_1RE1LC_1LF1LA_1RC0LE_0RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_05 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0RA1LE_0LC0RF_1LG1RC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_0LA1RE_0RC0LF_1RG1LC_0RE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_06 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE0LE_1LC0RG_0RE1RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LF0RD_1RE0RE_1RC0LG_0LE1LB_0RG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_07 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_1RC0RF_1LD1LF_1RG0LC_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_1LC0LF_1RD1RF_1LG0RC_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0RD_0RB1LE_1LD1RC_1RA0RC_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG0LD_0LB1RE_1RD1LC_1LA0LC_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RC0LD_0LE0RA_0LC1LE_1RD1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LC0RD_0RE0LA_0RC1RE_1LD1LG_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RD1LC_0LF0LE_1LA0RA_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LD1RC_0RF0RE_1RA0LA_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_11 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1RG_1RF0LE_1LG0LC_0RG1RA_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD1LG_1LF0RE_1RG0RC_0LG1LA_0LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_12 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RA_0LG0RE_0RF1RC_1RG0LC_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LA_0RG0LE_0LF1LC_1LG0RC_1RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1LE1RG_1LF1RB_0LB0RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_1RE1LG_1RF1LB_0RB0LB_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0LB_1LB0LF_1LD1LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0RB_1RB0RF_1RD1RE_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_15 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LE1RA_1LB0RG_1LE0LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LE_1RE1LA_1RB0LG_1RE0RC_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_16 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_0RE0LD_0LF1RG_0LG1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_0LE0RD_0RF1LG_0RG1RE_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_17 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_0LB0LE_1LF0RE_1RF0LC_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_0RB0RE_1RF0LE_1LF0RC_0LC0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_18 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0LD0RE_1LF1LA_1LB0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0RD0LE_1RF1RA_1RB0RE_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_19 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1LF0LC_0RB0RA_1LE1LF_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1RF0RC_0LB0LA_1RE1RF_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_20 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1RB0LE_0RG0LF_0LE0LB_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1LB0RE_0LG0RF_0RE0RB_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_21 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC0LA_0RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_22 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LG_0RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LF0LC_0LF1LC_1RG0RB_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_0RF0RC_0RF1RC_1LG0LB_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_1RD0LB_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_1LD0RB_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
