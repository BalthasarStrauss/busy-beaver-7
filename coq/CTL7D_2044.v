(* CTL7D_2044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_00 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0LE1RB_0LG1LF_1LC0LE_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0RE1LB_0RG1RF_1RC0RE_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_01 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RB_1LE1RC_1LG0LF_1LE1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LB_1RE1LC_1RG0RF_1RE1RG_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_02 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE0LB_1LC0LF_0LE0LD_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE0RB_1RC0RF_0RE0RD_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_03 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LD_0LE0RA_1RF1LD_1LG0LC_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RD_0RE0LA_1LF1RD_1RG0RC_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_04 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_1RE0RC_1RF0RA_1LC0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RF_1LE0LC_1LF0LA_1RC0RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_05 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RA_1LE0RA_1RG0LF_1RE0LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD1LA_1RE0LA_1LG0RF_1LE0RE_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_06 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RC_0LF1LE_0LG0LA_0RB0LD_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LC_0RF1RE_0RG0RA_0LB0RD_1LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_1LG0LC_1LF0RB_1LA1RD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_1RG0RC_1RF0LB_1RA1LD_1LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_1RF0LE_1LC1LA_0RE0RB_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_1LF0RE_1RC1RA_0LE0LB_1RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_09 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LC_0LE1LD_1RA1LG_0RD0RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RC_0RE1RD_1LA1RG_0LD0LE_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_0LE0LD_0LF0LG_1LA1LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_0RE0RD_0RF0RG_1RA1RD_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_0LE1LD_0RA0LE_1LF0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_0RE1RD_0LA0RE_1RF0RG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_0LE1LD_0RA0LE_1LF0LG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_0RE1RD_0LA0RE_1RF0RG_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF1LE_1RB0LF_1RA0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RF1RE_1LB0RF_1LA0RE_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_1LF0LE_1RA0LC_0RB0RC_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_1RF0RE_1LA0RC_0LB0LC_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_16 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1LE1RA_1RG0LF_1RE0LC_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1RE1LA_1LG0RF_1LE0RC_1RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_17 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RB_1LE0RF_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LB_1RE0LF_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RD_1LE1RB_1LF0LE_0LG0LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LD_1RE1LB_1RF0RE_0RG0RC_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_19 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_20 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LE_1RF1RB_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RE_1LF1LB_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_21 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RE_1RA1LB_0RF0LD_0RB1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LE_1LA1RB_0LF0RD_0LB1LG_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2044_22 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RG_1LD0RE_1RB1RF_1LB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LG_1RD0LE_1LB1LF_1RB0RF_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_23 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_1RE0LD_0LB1RB_1RG0LF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_1LE0RD_0RB1LB_1LG0RF_0RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2044_24 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1RG0LE_1RD0LF_0LE0RA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LE_1LG0RE_1LD0RF_0RE0LA_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
