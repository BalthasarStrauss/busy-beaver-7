(* CTL7D_1498.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1498) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_00 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LB0LD_1RA0RF_1RC1RG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_0RB0RD_1LA0LF_1LC1LG_1LG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_01 : ~halts (TM_from_str "1RB---_1LC1LB_1RF1LD_0LE0LG_1LB0RF_0RE1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF1RD_0RE0RG_1RB0LF_0LE1LF_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_02 : ~halts (TM_from_str "1RB---_1LC1LF_1LG0LD_1RE1LA_0RB0RF_1RE0LC_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RG0RD_1LE1RA_0LB0LF_1LE0RC_0LE0RF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1498_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RE0RC_1RA1RG_1LB0LC_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LE0LC_1LA1LG_1RB0RC_1LC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_04 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_1LB0LD_0RA1RE_1RC0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LE1RD_1RB0RD_0LA1LE_1LC0LG_1LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_05 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0LB_0RE0LC_0RB1RF_1RG0RC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0RB_0LE0RC_0LB1LF_1LG0LC_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1498_06 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0RB_1LA0LE_1RF1LG_0RD0LC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0LB_1RA0RE_1LF1RG_0LD0RC_0LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RF1LD_1RC0LE_0LD0LB_1RD0RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LF1RD_1LC0RE_0RD0RB_1LD0LG_0LA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RD1LE_0RA1LB_0RE1RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LD1RE_0LA1RB_0LE1LG_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LC_0RE0LC_1RB1LE_1RA0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RC_0LE0RC_1LB1RE_1LA0LG_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LB_1RA0RE_0RF1RD_1RD0LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD1RB_1LA0LE_0LF1LD_1LD0RG_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA0LF_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA0RF_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA0LF_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA0RF_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_0RF0LB_1RF0RB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_0LF0RB_1LF0LB_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_1LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_15 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LC_0LE0LD_1RE0RF_0LF1RB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RC_0RE0RD_1LE0LF_0RF1LB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_16 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_0LF0LE_1LC0RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_0RF0RE_1RC0LE_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_17 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE1RC_0LF0RG_1LB0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE1LC_0RF0LG_1RB0RC_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_18 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LF_1LA0RF_0RB1LE_0RG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RF_1RA0LF_0LB1RE_0LG1RF_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_19 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_0LE1RD_1RF0LC_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LC_0RE1LD_1LF0RC_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_20 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_1LD0LB_1RA0RG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_1RD0RB_1LA0LG_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_21 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1LB0RG_1RC1LF_0LC0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1RB0LG_1LC1RF_0RC0RD_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_22 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RG_1LC0LF_1LB1RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LG_1RC0RF_1RB1LE_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_23 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LE0RB_1LF0LB_1RG0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1RE0LB_1RF0RB_1LG0RE_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1498_24 : ~halts (TM_from_str "1RB---_1RC0LF_0LC1RD_1LE0RE_1RG1LB_0LG0LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RC1LD_1RE0LE_1LG1RB_0RG0RB_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
