(* CTL7D_3062.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3062) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_0RA---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_0LA---_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0RD_1RF1LE_0LD0LE_1RC0LE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RG0LD_1LF1RE_0RD0RE_1LC0RE_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RG0LD_1LE0RC_1LF1LD_1LC0LA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LG0RD_1RE0LC_1RF1RD_1RC0RA_1LD1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_03 : ~halts (TM_from_str "1RB---_1LC1LC_0LD1LB_1RE0LC_0RD1RF_1LF0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0RD1RB_1LE0RC_0LD1LF_1RF0LG_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_04 : ~halts (TM_from_str "1RB---_1LC1LC_0RE0RD_0RC0LB_1LE1LF_0LG1LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0LE0LD_0LC0RB_1RE1RF_0RG1RA_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_05 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LE1LB_1RC1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_1RE1RB_1LC1RG_0LA1LE_1RB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_06 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RC_1LA1RG_0LG0LF_0LB1LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LD1LC_1RA1LG_0RG0RF_0RB1RE_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LE1LD_1LC0LC_0RA0LE_1RA1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RE1RD_1RC0RC_0LA0RE_1LA1LG_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3062_08 : ~halts (TM_from_str "1RB---_1LC1LF_1RD1LB_1RE1RD_1LB0RE_1LG0LB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD1RB_1LE1LD_1RB0LE_1RG0RB_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_09 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1LB_1RE0LB_0RF0RE_0LA0RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RD1RB_1LE0RB_0LF0LE_0RA0LD_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_10 : ~halts (TM_from_str "1RB---_1LC1LG_0RE1LD_0LE0LC_1RF0LC_1RG1RA_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LE1RD_0RE0RC_1LF0RC_1LG1LA_1LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0LF_1LD0RF_0RE1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0RF_1RD0LF_0LE1RC_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_12 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LD_0RG0RF_0RC1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RD_0LG0LF_0LC1RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3062_13 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0LB_0LE0RG_1RF0LF_1RG1LB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0RB_0RE0LG_1LF0RF_1LG1RB_1LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_14 : ~halts (TM_from_str "1RB---_1LC1RC_1RF0LD_0LE0LG_1RE0RF_1RA1RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LF0RD_0RE0RG_1LE0LF_1LA1LF_0RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_15 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_1RA0LG_0LF0RC_1RB1LF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LE0RD_1LA0RG_0RF0LC_1LB1RF_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_16 : ~halts (TM_from_str "1RB---_1LC1RF_0LB1LD_0LE1RE_0RA0LG_0RD1RC_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RB1RD_0RE1LE_0LA0RG_0LD1LC_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3062_17 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1RD_1LE1LD_0RB0LC_1RB0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1LD_1RE1RD_0LB0RC_1LB0LG_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_18 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LG_1RG0RE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RG_1LG0LE_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_19 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LC_0LE0RE_0RA0LC_1RB0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RC_0RE0LE_0LA0RC_1LB0LG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_20 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF1RB_1RF0RB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF1LB_1LF0LB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_21 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LE_0LF0LB_1RG1LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RE_0RF0RB_1LG1RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_22 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1RD_0RC1RE_1RF0LG_1LE1RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE1LD_0LC1LE_1LF0RG_1RE1LA_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3062_23 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RG_0LE0LC_1LF1RG_1LB0LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0LG_0RE0RC_1RF1LG_1RB0RF_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3062_24 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RG_1LD1RE_1RB0LF_1RC0LE_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LG_1RD1LE_1LB0RF_1LC0RE_0LF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
