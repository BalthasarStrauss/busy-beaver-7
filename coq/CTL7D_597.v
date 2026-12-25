(* CTL7D_597.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 597) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0LA_1RF0RF_1LB0RC_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0RA_1LF0LF_1RB0LC_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_597_01 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0RD_1RF0LE_1RC1RA_1LB0RE_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF0LD_1LF0RE_1LC1LA_1RB0LE_0RE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_02 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LD_1LE1LB_1LF0LA_1RG0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1RD_1RE1RB_1RF0RA_1LG0RE_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_03 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0LC_1LE1RE_0LF0LE_1RG1RA_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0RC_1RE1LE_0RF0RE_1LG1LA_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_1LB0RF_1RF0LF_0RD1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0RD_1RB0LF_1LF0RF_0LD1RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_0LE1RE_0RB1RB_1LG0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_0RE1LE_0LB1LB_1RG0RC_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LG_0RA1RF_0LD0RE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RG_0LA1LF_0RD0LE_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_07 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1LB_0RA1LE_0LF0RG_1RA0LB_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LD1RB_0LA1RE_0RF0LG_1LA0RB_0RC1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RG0LG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LG0RG_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1RE0LC_1RA1RB_1RG1RF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1LE0RC_1LA1LB_1LG1LF_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LB1LC_1RA1RG_0RE0LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE1RD_0RB1RC_1LA1LG_0LE0RC_1LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_597_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LE_1LB1LF_0LA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RE_1RB1RF_0RA1LG_1LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_0LE1RA_1RG1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_0RE1LA_1LG1LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_1LF1RA_1RG1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_1RF1LA_1LG1LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LC1LC_1RF0LA_1LG1RF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RC1RC_1LF0RA_1RG1LF_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RG0LE_0LF0RA_1RC1LD_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LG0RE_0RF0LA_1LC1RD_1LF1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LB_0LE0RC_1RF1LE_1LD0RA_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RB_0RE0LC_1LF1RE_1RD0LA_0RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_17 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD0RE_1LA0RF_0RG1LD_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD0LE_1RA0LF_0LG1RD_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_18 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_0RE1LF_0RF0RG_1LA0LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_0LE1RF_0LF0LG_1RA0RC_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_19 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LA_0LB1LE_1LD0RB_1LE0RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LF1RA_0RB1RE_1RD0LB_1RE0LG_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_597_20 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RD_1LE0RC_1LF0LG_1LG0RD_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LD1LD_1RE0LC_1RF0RG_1RG0LD_0RB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_21 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LD_1RA0LC_0RC1RF_0LB0RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RD_1LA0RC_0LC1LF_0RB0LG_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_22 : ~halts (TM_from_str "1RB---_1LC1LE_1RF0LD_1LE0LG_1LF1LB_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF0RD_1RE0RG_1RF1RB_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_597_23 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1LE0LC_1LF1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1RE0RC_1RF1RB_0LG0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_597_24 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1RC0LE_1LD0RG_0LA1LA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF0LD_1LC0RE_1RD0LG_0RA1RA_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
