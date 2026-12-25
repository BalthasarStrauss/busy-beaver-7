(* CTL7D_020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 20) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_00 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LC_0RE0RB_1LF0RE_0LG0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RC_0LE0LB_1RF0LE_0RG0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_01 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE0LB_1LF1LG_0RE0LC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE0RB_1RF1RG_0LE0RC_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_02 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE0LB_1LF1LG_0RE0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE0RB_1RF1RG_0LE0RG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE0LB_1LF1LG_1RD0LC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE0RB_1RF1RG_1LD0RC_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_04 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE0LB_1LF1LG_1RD0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE0RB_1RF1RG_1LD0RG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_05 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE1RB_1LF1LG_0LB0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE1LB_1RF1RG_0RB0RG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_06 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE1RB_1LF1LG_1RD0LC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE1LB_1RF1RG_1LD0RC_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_07 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE1RB_1LF1LG_1RD0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE1LB_1RF1RG_1LD0RG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_08 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE1RB_1LC1LG_1LC0LE_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE1LB_1RC1RG_1RC0RE_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_09 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE1RB_1LF1RC_1LC0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE1LB_1RF1LC_1RC0RG_0RF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_10 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1RE_1LD0LE_1RA0LF_1LC0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD1LE_1RD0RE_1LA0RF_1RC0RG_1RC1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_11 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LD_1LE0RF_1LA1LC_1LD1RG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RD_1RE0LF_1RA1RC_1RD1LG_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_12 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LD_1LE0RF_1LA1LC_1LD1RG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RD_1RE0LF_1RA1RC_1RD1LG_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_13 : ~halts (TM_from_str "1RB---_0RC1RB_1RD1RA_1LE1LG_0RB0LF_0LE0LD_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD1LA_1RE1RG_0LB0RF_0RE0RD_0LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_14 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LE0RE_0LF1RE_0RA0LG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RE0LE_0RF1LE_0LA0RG_0RB1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_15 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LE0RE_0LF1RE_0RA0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RE0LE_0RF1LE_0LA0RG_1RD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_16 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LC_0RE0RF_1LF0RA_0LG1RE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RC_0LE0LF_1RF0LA_0RG1LE_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_17 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_1LE0RG_1LG0LF_0LD1LC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RD_1RE0LG_1RG0RF_0RD1RC_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_18 : ~halts (TM_from_str "1RB---_0RC1RD_1LC0RB_1LE0LD_0LF0RC_1LG1RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RC0LB_1RE0RD_0RF0LC_1RG1LA_1LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_19 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LF_0LE0RE_0RA0LF_1RA1LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RF_0RE0LE_0LA0RF_1LA1RG_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_20 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RG_0LE0LF_0RA0LC_1RB1LC_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LG_0RE0RF_0LA0RC_1LB1RC_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_21 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RD_0LB1RB_1LF1RA_1LG0LF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LD_0RB1LB_1RF1LA_1RG0RF_0RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_020_22 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LE_1LC0RA_1RC0LG_1RB0RD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD0RE_1RC0LA_1LC0RG_1LB0LD_1LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_23 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_1LE0LG_1LF1RE_0RE0LC_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_1RE0RG_1RF1LE_0LE0RC_0RD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_24 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_1LE0LE_1LF1RE_1RC0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_1RE0RE_1RF1LE_1LC0RD_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
