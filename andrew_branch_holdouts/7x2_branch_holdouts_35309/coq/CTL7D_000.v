(* CTL7D_000.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 0) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_00 : ~halts (TM_from_str "1RB---_0LC0RA_1RE0LD_1LC1RB_0RF1RE_1RG1LF_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1LE0RD_1RC1LB_0LF1LE_1LG1RF_1LD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_01 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RC_1LB1RE_0RF1RG_1RD1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LC_1RB1LE_0LF1LG_1LD1RF_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_02 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RD_0RF1RG_1RC1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1LD_0LF1LG_1LC1RF_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_03 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RE_0RF1RG_1RD1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1LE_0LF1LG_1LD1RF_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_04 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0LA_1RB1LF_1LE0LD_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_0RE0RA_1LB1RF_1RE0RD_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_05 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_000_08 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LC_0LE0RE_1RF1LC_1LC0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RC_0RE0LE_1LF1RC_1RC0LG_1RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_09 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_10 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_12 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1LC_1LE0RF_0LA1LB_1RC1RF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1RC_1RE0LF_0RA1RB_1LC1LF_0RD0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_13 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_14 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_15 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RG_1LE1RC_0RD0LF_0LD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LG_1RE1LC_0LD0RF_0RD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_16 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_1LB1RE_0RF1RG_1RD1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_1RB1LE_0LF1LG_1LD1RF_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_17 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_1LC1RE_0RF1RG_1RD1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_1RC1LE_0LF1LG_1LD1RF_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_000_18 : ~halts (TM_from_str "1RB---_1LC0RA_0RD0LD_1RE0LG_1RF0LE_1LC0RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LD0RD_1LE0RG_1LF0RE_1RC0LC_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_000_19 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LB_0RB1RG_1RD0RA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LE0RB_0LB1LG_1LD0LA_0LD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_000_20 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LB_0RB1RG_1RD0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LE0RB_0LB1LG_1LD0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_21 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LE1RF_1LC0RA_1RD1RG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_0RE1LF_1RC0LA_1LD1LG_0LF1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_000_22 : ~halts (TM_from_str "1RB---_1LC1RG_0RD0LD_1RE0LG_1RF0LE_1LC0RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LD0RD_1LE0RG_1LF0RE_1RC0LC_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_23 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RE_1LA0RF_0LB1LE_1RA1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LE_1RA0LF_0RB1RE_1LA1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_000_24 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_1LF0RE_1RB1RD_1LB1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LB_1RF0LE_1LB1LD_1RB1RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
