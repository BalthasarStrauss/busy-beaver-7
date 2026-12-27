(* CTL7D_3768.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3768) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RE0LD_1LB0RA_1RF0LD_0RG1RC_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LE0RD_1RB0LA_1LF0RD_0LG1LC_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RD0LC_1LB1RD_1RF0LE_0RG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LD0RC_1RB1LD_1LF0RE_0LG0LA_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_02 : ~halts (TM_from_str "1RB---_0LC1LC_0LD1LC_1RE0LE_0RF1LG_0LG0RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD1RC_1LE0RE_0LF1RG_0RG0LC_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_03 : ~halts (TM_from_str "1RB---_0LC1LE_1LC1LD_1RB1LB_0LE1RF_0RG0RF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1RC1RD_1LB1RB_0RE1LF_0LG0LF_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3768_04 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LB_1RE0RA_1RF1RB_1LG0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RD1RB_1LE0LA_1LF1LB_1RG0LD_1RE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_05 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RG_0RE0RG_0LF1RA_1LG1LF_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LG_0LE0LG_0RF1LA_1RG1RF_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_06 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_0RG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_0LG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_07 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_1LB0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_1RB0LA_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3768_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RF_1LE0RB_0LF1LD_1RA0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LF_1RE0LB_0RF1RD_1LA0RG_1RG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1LE0RA_1LF0LF_1LG0LE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1RE0LA_1RF0RF_1RG0RE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RG_0RD0RE_1LE0LF_0LA1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LG_0LD0LE_1RE0RF_0RA1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RG_1LE0RC_1LF1LD_1RG0LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LG_1RE0LC_1RF1RD_1LG0RE_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_12 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RG_0LE---_0LF1LE_0RA0LB_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LG_0RE---_0RF1RE_0LA0RB_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_13 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_1LE0RG_1LG0LF_1LB1LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RD_1RE0LG_1RG0RF_1RB1RC_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_14 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RG_0LE0LD_0RF0LC_1RF0RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LG_0RE0RD_0LF0RC_1LF0LA_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_15 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RB_1LD0LA_1LE0LF_1LC1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LB_1RD0RA_1RE0RF_1RC1RG_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_16 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LF_0LB1RG_1LF0LF_1LC0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RF_0RB1LG_1RF0RF_1RC0RE_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_17 : ~halts (TM_from_str "1RB---_0RC1RG_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_18 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LD_1LE1LB_0LF0LC_1LA0LG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RD_1RE1RB_0RF0RC_1RA0RG_1LD0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_19 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RC_0LE0LG_1RC0LF_0RB1RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LC_0RE0RG_1LC0RF_0LB1LA_1LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_20 : ~halts (TM_from_str "1RB---_1LB0LC_1RC1RD_0RE0RA_0RB0LF_1LE0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LC1LD_0LE0LA_0LB0RF_1RE0RG_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_21 : ~halts (TM_from_str "1RB---_1LB1RC_1RE0LD_1LG0LC_1RF0RA_0RB0LE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LE0RD_1RG0RC_1LF0LA_0LB0RE_0LB1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_22 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LC_1RE0LE_0RF0LG_1LB0RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RC_1LE0RE_0LF0RG_1RB0LC_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_23 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1RG1RC_1LF1RG_0LB1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1LG1LC_1RF1LG_0RB1RF_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3768_24 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_1RC1RF_0RD0LB_0LG1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RE0RD_1LC1LF_0LD0RB_0RG1LG_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
