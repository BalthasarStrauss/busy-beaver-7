(* CTL7D_3061.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3061) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_00 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0RG_0LE0LG_1LF0LB_0LA1LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RD0LG_0RE0RG_1RF0RB_0RA1RE_1LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_01 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LF_1RE0LA_0LB0RG_1LC0LD_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RF_1LE0RA_0RB0LG_1RC0RD_1LC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_02 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RF_1LE0LA_1LC0LG_1LB0LD_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LF_1RE0RA_1RC0RG_1RB0RD_1RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LE0LF_0LG1RA_1RA0RD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RE0RF_0RG1LA_1LA0LD_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3061_04 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LD_1LE1RA_0LD1RF_0RE1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RD_1RE1LA_0RD1LF_0LE1RG_1LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_05 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE0LG_1RC0LD_0RE0RA_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE0RG_1LC0RD_0LE0LA_1RD1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3061_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LC_1LE1LC_1LA1LF_0LD1LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RC_1RE1RC_1RA1RF_0RD1RD_1LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1LE0LF_1LC0LD_0RD1RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RE_1RE0RF_1RC0RD_0LD1LA_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3061_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1LE_1RE1LB_1LC1RF_0RA0LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1RE_1LE1RB_1RC1LF_0LA0RC_1LB0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_09 : ~halts (TM_from_str "1RB---_1LB0RC_1RE0LD_1LC0LG_0LB0RF_0RG0LD_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1LE0RD_1RC0RG_0RB0LF_0LG0RD_1RD1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_10 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_1LE0RC_1LB1LD_0RE0RG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_1RE0LC_1RB1RD_0LE0LG_1LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_11 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_0RE0RA_0RF1RD_1LG1RF_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_0LE0LA_0LF1LD_1RG1LF_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_12 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_0RF0RE_1RD0LE_1LB0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_0LF0LE_1LD0RE_1RB0LG_0LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_13 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1RD_1RG1RE_0RB0LF_0RC0LE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD1LD_1LG1LE_0LB0RF_0LC0RE_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_14 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1LB_1RE0LF_1RG1RB_1LB0RE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD1RB_1LE0RF_1LG1LB_1RB0LE_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_15 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LC1LG_1RF0LD_1RB0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RC1RG_1LF0RD_1LB0LA_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_16 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0RD_0LE1LD_1RF0LF_0RB0LG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD0LD_0RE1RD_1LF0RF_0LB0RG_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3061_17 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0LC_1LC1RF_1RG0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE0RD_0LE0RC_1RC1LF_1LG0RB_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_1RG1LF_0RF0LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_1LG1RF_0LF0RB_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_19 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LG_0LD0RF_0RA1RE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RG_0RD0LF_0LA1LE_1RC0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_20 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LE_0LA0LC_1RG0RB_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA1RE_0RA0RC_1LG0LB_1RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3061_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_1LE0LB_0LF0LG_0RA1RB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_1RE0RB_0RF0RG_0LA1LB_0RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_22 : ~halts (TM_from_str "1RB---_1LC0RF_1LB1LD_0LE1LC_0RA0LE_1RG1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RB1RD_0RE1RC_0LA0RE_1LG1LF_1LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1RD_1RG0RC_0LF1LF_0LG0LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1LD_1LG0LC_0RF1RF_0RG0RE_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3061_24 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1LC1LA_0LG1RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1RC1RA_0RG1LB_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
