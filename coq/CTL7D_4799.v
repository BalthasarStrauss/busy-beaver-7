(* CTL7D_4799.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4799) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_00 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LE_1RE0LC_1LC0RF_1RE0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RE_1LE0RC_1RC0LF_1LE0LA_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RC_0LE0LG_1LC1RF_0RB1RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LC_0RE0RG_1RC1LF_0LB1LA_1LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_02 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RC_0LE0LG_1RC1RF_0RB1RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LC_0RE0RG_1LC1LF_0LB1LA_1LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RG_1LE0LA_0LF0LD_0RA0LE_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LG_1RE0RA_0RF0RD_0LA0RE_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_04 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RG_1LE0LE_0LF0LD_0RA0LE_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LG_1RE0RE_0RF0RD_0LA0RE_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_05 : ~halts (TM_from_str "1RB---_1LC0LB_0LA0LD_1RE1LC_1RF0RG_1LB1RD_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RA0RD_1LE1RC_1LF0LG_1RB1LD_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_0RG1LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_0LG1RC_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RF0RE_1RD0LC_0RG1RA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LF0LE_1LD0RC_0LG1LA_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0LB0RA_1RG1RF_1RC1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_0RB0LA_1LG1LF_1LC1LG_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0LB0RA_1RG1RF_1RC1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_0RB0LA_1LG1LF_1LC1LG_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LC_1LB0RF_1LD1RA_0RD1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD0RC_1RB0LF_1RD1LA_0LD1LG_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RE0LD_0LB0LG_1RF1RC_1RD1RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LE0RD_0RB0RG_1LF1LC_1LD1LE_1RD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1RG0RE_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1LG0LE_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_13 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_0RE0LB_1LG1LF_1RE1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RC_0LE0RB_1RG1RF_1LE1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_14 : ~halts (TM_from_str "1RB---_1LC0RB_0RC0LD_1RA1LE_0LF1LF_1RG0LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LC0RD_1LA1RE_0RF1RF_1LG0RE_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_15 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0LG_1RF0LC_1RG0RE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0RG_1LF0RC_1LG0LE_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_16 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1LC_1RF0LC_1RG0RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC1RC_1LF0RC_1LG0LE_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_17 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1LG_1RF0LC_1RG0RE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC1RG_1LF0RC_1LG0LE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_18 : ~halts (TM_from_str "1RB---_1LC0RC_1LE1RD_1LD0RE_1LF1LA_0LG1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE1LD_1RD0LE_1RF1RA_0RG1RE_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_19 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG1RE_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG1LE_0RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_20 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG1RE_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG1LE_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_21 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RG1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LG1RD_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_22 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LC_1RF1RA_1RG0RD_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB0RC_1LF1LA_1LG0LD_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4799_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE1LA_1RA1RB_1LB0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0RE1RA_1LA1LB_1RB0LG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4799_24 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_1RE1LB_1LG1RF_0LG0RC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_1LE1RB_1RG1LF_0RG0LC_1RA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
