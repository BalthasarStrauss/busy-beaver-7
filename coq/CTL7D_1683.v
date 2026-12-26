(* CTL7D_1683.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1683) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1RE0LC_0LE1RA_1LB0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_1LE0RC_0RE1LA_1RB0LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_0LG0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_0RG0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_1RE0LG_1RF1LE_1RB0RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_1LE0RG_1LF1RE_1LB0LD_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_03 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1RA0LB_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1LA0RB_1LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_04 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1RE0LC_0RF0RC_1RA0LA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1LE0RC_0LF0LC_1LA0RA_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0LD_1RE0LC_0LB0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0RD_1LE0RC_0RB0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RG0LE_1RF1LB_0RD1RA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1LG0RE_1LF1RB_0LD1LA_0RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_08 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LE_1LC1RF_0LF0LC_0LG1RD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0RE_1RC1LF_0RF0RC_0RG1LD_1LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1683_09 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RA_1LB0LF_1LG0RD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1LE1LA_1RB0RF_1RG0LD_0LF1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_10 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_0LB1LB_1RF0RE_0LD0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_0RB1RB_1LF0LE_0RD0LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF1RG_1RA1RC_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_0RF1LG_1LA1LC_0RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_12 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RF1LB_0LF0LB_1RA0RG_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1LF1RB_0RF0RB_1LA0LG_0RF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RD_1RB0LF_1RD1LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LD_1LB0RF_1LD1RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1683_14 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_0RE1LD_0RA1RF_1LB0LD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LG_0LE1RD_0LA1LF_1RB0RD_0RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_15 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LG_0LE0LD_0LF0RG_1RF0RA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RG_0RE0RD_0RF0LG_1LF0LA_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1LE0LE_1RB0LF_1RE0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1RE0RE_1LB0RF_1LE0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0RG0LE_1RB0LF_1LE0LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0LG0RE_1LB0RF_1RE0RE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_19 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_20 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1LE_1LB0RA_0RG0LF_1RA1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD1RE_1RB0LA_0LG0RF_1LA1RG_0RF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_21 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_1LE0LG_1LF1RE_0LA0LG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LA_1RE0RG_1RF1LE_0RA0RG_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_22 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_1LF1LE_1RG0LD_0LE0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD1LG_1RF1RE_1LG0RD_0RE0LE_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_0LE0LC_1LA0LD_1RG1RA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_0RE0RC_1RA0RD_1LG1LA_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1683_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0LF0LE_0LC0LE_1RD0RA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0RF0RE_0RC0RE_1LD0LA_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
