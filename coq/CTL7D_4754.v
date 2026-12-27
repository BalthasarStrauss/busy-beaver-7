(* CTL7D_4754.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4754) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_00 : ~halts (TM_from_str "1RB---_0LC0LB_1LE1RD_1RC1RF_1RF0LE_1LB0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1RE1LD_1LC1LF_1LF0RE_1RB0LG_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LB1LD_1RB1RE_1RC1RF_1LG1RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RB1RD_1LB1LE_1LC1LF_1RG1LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_1RC0LC_1RF0LB_0RG0RE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE1RD_1LC0RC_1LF0RB_0LG0LE_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LD_1LE1LD_1RB0LC_0RA1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RD_1RE1RD_1LB0RC_0LA1LG_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4754_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LB1RD_1RE1LA_1LF0LF_0RD1LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RB1LD_1LE1RA_1RF0RF_0LD1RE_0LC0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_05 : ~halts (TM_from_str "1RB---_0LC1LE_0RA0LD_1LB1RF_1LD1RC_0RG1LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_0LA0RD_1RB1LF_1RD1LC_0LG1RC_1LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_06 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_0RG0RB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_0LG0LB_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_07 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_1RG0RB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_1LG0LB_1RG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_08 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LD0LE_0LA1RF_1RF0LG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RD0RE_0RA1LF_1LF0RG_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_09 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LA_1LE1RE_1RG0LF_1LE1LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RA_1RE1LE_1LG0RF_1RE1RF_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4754_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RG_0LA1LE_1RC0LF_1LD0LB_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA1LG_0RA1RE_1LC0RF_1RD0RB_0LD0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_11 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RA_1LE0LG_1LF1LC_1RG0LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LA_1RE0RG_1RF1RC_1LG0RE_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_12 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_0RE0LB_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_0LE0RB_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_13 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RD_1LE1RG_1LF0LE_0LA0LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD1LD_1RE1LG_1RF0RE_0RA0RB_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_14 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_1LE1RC_1RG1LF_1RC0LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_1RE1LC_1LG1RF_1LC0RE_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_15 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LF0RF_1RG0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RF0LF_1LG0RC_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4754_16 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LF0RE_0RF1RD_0LG0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_0RF0LE_0LF1LD_0RG0LA_0RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_17 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0RD_1LG1RE_0RF1RD_0LD0RA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0LD_1RG1LE_0LF1LD_0RD0LA_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_18 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_1RC1LD_1LF0LC_1LA0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LB_1LC1RD_1RF0RC_1RA0RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_19 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0LE1LB_1RF1LC_1RG0RA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_0RE1RB_1LF1RC_1LG0LA_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_20 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1RE1LD_1RF0LE_1RA1RC_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1LE1RD_1LF0RE_1LA1LC_1LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_21 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_0LE0LC_1RA0LE_0RG1RF_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RA1RD_0RE0RC_1LA0RE_0LG1LF_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_0RG1RC_0LF0LC_1RA1LA_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0LD_0LG1LC_0RF0RC_1LA1RA_0LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4754_23 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1LE0RE_0RB1RF_0LB0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG1RD_1RE0LE_0LB1LF_0RB0LD_0RA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4754_24 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1RC_1RB0LE_1RG0LF_1LE0LD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1LC_1LB0RE_1LG0RF_1RE0RD_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
