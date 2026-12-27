(* CTL7D_3649.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3649) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1RA0LC_0RG0RF_1LB1RE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RB_1LA0RC_0LG0LF_1RB1LE_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3649_01 : ~halts (TM_from_str "1RB---_1LC1RE_0RD1LD_0LE0LG_0LF0RG_1RA1RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LD1RD_0RE0RG_0RF0LG_1LA1LF_1LC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LE1LD_1LB1LF_0RE1RF_1RA0LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RE1RD_1RB1RF_0LE1LF_1LA0RG_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_03 : ~halts (TM_from_str "1RB---_1LC1RE_1RA1LD_1LE0LF_0RF1LG_1RB0LE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LA1RD_1RE0RF_0LF1RG_1LB0RE_0RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB0RB_1RA1LF_0LG0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB0LB_1LA1RF_0RG0RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_05 : ~halts (TM_from_str "1RB---_1LC1RF_0RE1LD_1RE0LG_1LF0RC_0LA1RB_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE1RD_1LE0RG_1RF0LC_0RA1LB_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0RE0LC_1LB0RG_1RD0LE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_0LE0RC_1RB0LG_1LD0RE_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RE0RB_1LF1RG_1RG1LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1LE0LB_1RF1LG_1LG1RD_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_1LF1LB_0RB1RB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_1RF1RB_0LB1LB_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LF_1RE0RB_1RG0LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RF_1LE0LB_1LG0RD_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_0LF0LE_1LC1LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_0RF0RE_1RC1RC_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LC_1RD0RF_1RA0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RC_1LD0LF_1LA0LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_12 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LF_1RC1LE_0LG0LC_1LD1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0RF_1LC1RE_0RG0RC_1RD1LG_0LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_13 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LG_0LF1LE_0LF0LC_0RB1LB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0RG_0RF1RE_0RF0RC_0LB1RB_1RD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_14 : ~halts (TM_from_str "1RB---_1RC0LB_1RD1LE_0LE1RB_1RF1LC_1LD0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD1RE_0RE1LB_1LF1RC_1RD0LG_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RG0RA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LG0LA_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_16 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RG_1LE1RA_1LB0LF_1LE0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LG_1RE1LA_1RB0RF_1RE0RE_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_17 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_1RF1LB_1LB0RD_0LD0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_1LF1RB_1RB0LD_0RD0LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_18 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1LD0RE_1RA0LE_0LB1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LD_1RD0LE_1LA0RE_0RB1RG_0RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_19 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_1RG1LE_0LE0LF_1LB0RD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_1LG1RE_0RE0RF_1RB0LD_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_20 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0LE1LD_0LG1RF_1LB0RC_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LE_0RE1RD_0RG1LF_1RB0LC_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_21 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RA_1LB1RE_0RF0RC_1LF0RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LA_1RB1LE_0LF0LC_1RF0LD_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_22 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1LA0LE_1RB0LF_1RE0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1RA0RE_1LB0RF_1LE0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_23 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RA_1LE0RG_0LF0LD_1LB0LE_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LA_1RE0LG_0RF0RD_1RB0RE_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3649_24 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_1RB1LE_0RG0LF_1LE1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LE_1LB1RE_0LG0RF_1RE1RE_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
