(* CTL7D_024.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 24) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0LD_1RD0RE_1LF0RB_0LG1LB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RF0RD_1LD0LE_1RF0LB_0RG1RB_1RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_01 : ~halts (TM_from_str "1RB---_1LC1RE_1LB0LD_1RA1LF_0RD1RG_0LG0LF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RB0RD_1LA1RF_0LD1LG_0RG0RF_1LD0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LD_1RA1LF_0LC0RB_1LG1LF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RD_1LA1RF_0RC0LB_1RG1RF_0RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_03 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LD_0LE0LC_1RA0RF_1RG0LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RD_0RE0RC_1LA0LF_1LG0RD_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LD_1RA0LC_1LF0LF_1RC0RG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RD_1LA0RC_1RF0RF_1LC0LG_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LD_1RA0RE_0LF1LF_0LC0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RD_1LA0LE_0RF1RF_0RC0LG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_0LE0LF_1RA0RC_0RC0LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_0RE0RF_1LA0LC_0LC0RD_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_0LE0LF_1RA0RC_1RD0LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_0RE0RF_1LA0LC_1LD0RD_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0LB1LG_1RF1LD_0RG0RF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_0RB1RG_1LF1RD_0LG0LF_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_09 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE0LB_1LA0LB_1LC1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE0RB_1RA0RB_1RC1LG_0LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LD_0LE0LD_1LA0RA_0RG1RB_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RD_0RE0RD_1RA0LA_0LG1LB_1LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0RD_0RB1LE_1LD1LE_1RA0RC_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG0LD_0LB1RE_1RD1RE_1LA0LC_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RC0LD_0LE0RA_0LC1LE_1RD1RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LC0RD_0RE0LA_0RC1RE_1LD1LG_1LC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_13 : ~halts (TM_from_str "1RB---_1LC1RF_1RC0RD_1RA1RE_1LF0LG_0RB0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LC0LD_1LA1LE_1RF0RG_0LB0RE_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1LF0LE_1LD0RC_1LA0RD_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1RF0RE_1RD0LC_1RA0LD_0LC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_15 : ~halts (TM_from_str "1RB---_1RC---_1LD1RG_0LD0LE_0LE1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD1LG_0RD0RE_0RE1RF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_16 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RF_1LE0RB_0LF0LG_1LC1LE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD1LF_1RE0LB_0RF0RG_1RC1RE_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_17 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_1RG0LE_1RB1LE_0RD0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LF_1LG0RE_1LB1RE_0LD0LE_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_18 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_1RG0LE_1RB1LE_0RD0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LF_1LG0RE_1LB1RE_0LD0LE_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_19 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LG_1RE0RA_0RF1RB_1LB1LF_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD0RG_1LE0LA_0LF1LB_1RB1RF_0RF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_20 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RE_0LA0LE_1RE0LF_1LB0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LE_0RA0RE_1LE0RF_1RB0LG_1LF1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_21 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LB_1LC1RE_0RF1RA_1RG1RD_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RB_1RC1LE_0LF1LA_1LG1LD_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_024_22 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RE_1LE0RC_0LB0LF_0LF1LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LE_1RE0LC_0RB0RF_0RF1RG_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_23 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1LG_0RE0LE_1RF0RA_0LC1RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1RG_0LE0RE_1LF0LA_0RC1LD_0RB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_24 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1LG_0RE0LE_1RF0RA_0LG1RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1RG_0LE0RE_1LF0LA_0RG1LD_0RB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
