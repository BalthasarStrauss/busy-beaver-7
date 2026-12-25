(* CTL7D_209.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 209) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_0LB0LB_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_0RB0RB_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_0LB0RD_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_0RB0LD_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_0LB0RD_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_0RB0LD_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_0LB1RG_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_0RB1LG_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_0LG0LB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_0RG0RB_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_1LG0LB_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_1RG0RB_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_1RD0LB_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_1LD0RB_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_209_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0LA0LE_0RB0LF_0LG1LE_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0RA0RE_0LB0RF_0RG1RE_1LG0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_0LB0LB_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_0RB0RB_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_0LB0RD_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_0RB0LD_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_1LG0LB_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_1RG0RB_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_1LG0LB_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_1RG0RB_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_1RD0LB_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_1LD0RB_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_1RE0LD_1LF1RG_0LG0LF_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LA_1LE0RD_1RF1LG_0RG0RF_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_1RE0LD_1LF1RG_0LG0LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LA_1LE0RD_1RF1LG_0RG0RF_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_15 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LF0LE_0LC0LF_1RA1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RF0RE_0RC0RF_1LA1RG_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_16 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0RC0LE_0LA0LF_0LG0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0LC0RE_0RA0RF_0RG0LG_1LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_209_17 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LD_1LE0RG_0LC0LF_0RB0LE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RD_1RE0LG_0RC0RF_0LB0RE_1LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_18 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RA_0LG0LC_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LA_0RG0RC_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_19 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1LG0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1RG0RC_1LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_20 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1RG0LC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1LG0RC_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_21 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1RG0LC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1LG0RC_0RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_22 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RG_1LG0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LG_1RG0RC_1LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_209_23 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1RC_1LB1RA_0LG1LC_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1LC_1RB1LA_0RG1RC_0LC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_24 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LG_0RE1LF_1LC1RA_1RB0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RG_0LE1RF_1RC1LA_1LB0RC_1RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
