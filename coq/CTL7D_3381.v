(* CTL7D_3381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1LG_1RB0LB_0RE0RC_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE1RG_1LB0RB_0LE0LC_0RC1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1LC_0LF0LG_0RA1RB_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE1RC_0RF0RG_0LA1LB_0RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_1RE0RB_0LE0LF_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_1LE0LB_0RE0RF_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_03 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LC_1LE0RF_1RD0LB_0LE0RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RC_1RE0LF_1LD0RB_0RE0LB_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_1RG1RC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_1LG1LC_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_05 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LD_0RG0RF_0RC0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RD_0LG0LF_0LC0RF_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LD_0RG0RF_0RC1RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RD_0LG0LF_0LC1LE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_07 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0RD_0LE0RB_1LF1RC_0LG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0LD_0RE0LB_1RF1LC_0RG0RF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_08 : ~halts (TM_from_str "1RB---_1LC1RC_1RG0RD_1LE0LE_1RF0LD_0LB0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LG0LD_1RE0RE_1LF0RD_0RB0LA_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_09 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LG_1RF1RA_1RE0RB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RG_1LF1LA_1LE0LB_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1LE0LA_0RB1LD_0RE1RG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1RE0RA_0LB1RD_0LE1LG_0LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RC1LE_1LA1LD_1RA1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LC1RE_1RA1RD_1LA1LG_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_0LG0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_0RG0LG_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_13 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LC_1RE0LF_1LD0RB_1RA1LD_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RC_1LE0RF_1RD0LB_1LA1RD_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_15 : ~halts (TM_from_str "1RB---_1RC0LB_1LC1LD_1LE1RB_1RF1LE_1RA1RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RC1RD_1RE1LB_1LF1RE_1LA1LG_0LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_16 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0LE_1RF0LC_0LC1LB_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0RE_1LF0RC_0RC1RB_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3381_17 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1LG_1RE1LB_0RF0LG_1RA1RD_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD1RG_1LE1RB_0LF0RG_1LA1LD_1RD1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_18 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LD0LE_1LA1LF_0LA0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RD0RE_1RA1RF_0RA0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_19 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1LE0RF_1LB0LD_0RG0RA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1RE0LF_1RB0RD_0LG0LA_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_20 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LB0RG_0LA0LF_1LE0LG_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RB0LG_0RA0RF_1RE0RG_1LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_21 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE1RE_1LF1RF_1RB0LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1RE1LE_1RF1LF_1LB0RG_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_22 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1RG1RE_1RF0RF_1RD1LB_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1LG1LE_1LF0LF_1LD1RB_1RB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3381_23 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RF_1LE0RC_1LB0LE_0RB0RA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LF_1RE0LC_1RB0RE_0LB0LA_0RE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3381_24 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_1RE0LB_0LF0LG_0RC1LE_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_1LE0RB_0RF0RG_0LC1RE_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
