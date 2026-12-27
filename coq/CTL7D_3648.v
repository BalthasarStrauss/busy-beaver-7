(* CTL7D_3648.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3648) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_00 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LB_1RB1LE_1LD0LA_1LE1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD0RB_1LB1RE_1RD0RA_1RE1LG_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3648_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LC_1RE1RA_0RD1LF_0LE0LF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD0RC_1LE1LA_0LD1RF_0RE0RF_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_02 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1RG0RE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1LG0LE_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC1RE_1RC0LF_0LD1LG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC1LE_1LC0RF_0RD1RG_0LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RD_1LF0RE_1RD1LA_1LG0LF_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LD_1RF0LE_1LD1RA_1RG0RF_0RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_05 : ~halts (TM_from_str "1RB---_1LC0RD_1RB1LC_1LF0RE_1LF1RB_1LG0LA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LB1RC_1RF0LE_1RF1LB_1RG0RA_0RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_06 : ~halts (TM_from_str "1RB---_1LC0RD_1RE1LD_1RE0RG_1RF1RB_0LF1RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE1RD_1LE0LG_1LF1LB_0RF1LA_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1RB_0RC0LG_1RA1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA1LB_0LC0RG_1LA1LG_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LB0RD_0RG0LE_1LF0LG_1RC0LE_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RB0LD_0LG0RE_1RF0RG_1LC0RE_1RE1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0LG_0LF0LC_0RA1RB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0RG_0RF0RC_0LA1LB_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LB_0LF0LG_0RA1RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RB_0RF0RG_0LA1LB_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LG1LD_1LE0LC_1RF1RC_0RG1RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG1RD_1RE0RC_1LF1LC_0LG1LB_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RB0LC_1RG1RB_1RE1RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0LB0RC_1LG1LB_1LE1LE_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE0LB_0LF0LG_0RA1RB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE0RB_0RF0RG_0LA1LB_0RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_1RE0RB_0LE0LF_1RG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_1LE0LB_0RE0RF_1LG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_15 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LC_1RF0RC_1LD0RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RC0RC_1LF0LC_1RD0LA_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_16 : ~halts (TM_from_str "1RB---_1LC1LB_0LE1LD_1LC0LD_0RF1RF_1LE1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RE1RD_1RC0RD_0LF1LF_1RE1LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_17 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_0LE1LD_1RF0LF_0RC0LG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_0RE1RD_1LF0RF_0LC0RG_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_18 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_1RE0RA_1RD0RF_1LF0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_1LE0LA_1LD0LF_1RF0RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_19 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0RD_0RG0LE_1LF1LA_1LB0LC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0LD_0LG0RE_1RF1RA_1RB0RC_1LC1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_20 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1RC0LE_1LD0RG_1LD1LA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF0LD_1LC0RE_1RD0LG_1RD1RA_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_21 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0LD_1LE0RF_1LF0LG_1RD1LA_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LD0RD_1RE0LF_1RF0RG_1LD1RA_0RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_22 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LA0LF_1RA1RE_0LG1LB_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_1RA0RF_1LA1LE_0RG1RB_1LG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3648_23 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_1LB0LG_1LF0LB_1LG0RF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE1RD_1RB0RG_1RF0RB_1RG0LF_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3648_24 : ~halts (TM_from_str "1RB---_1LC1RD_1RB0LD_1RE0LF_1RB0RA_1LD1LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LB0RD_1LE0RF_1LB0LA_1RD1RG_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
