(* CTL7D_1713.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1713) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RG---_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LF_1RE0RE_0RA0RD_0LG---_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RG_1LE0LE_0LF0LD_1RB0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LG_1RE0RE_0RF0RD_1LB0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_02 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RG_1RA---_1RC0LF_1RE0LB_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LG_1LA---_1LC0RF_1LE0RB_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1713_03 : ~halts (TM_from_str "1RB1LA_0RC1LG_0RD0LA_1LD0LE_1RF0LG_1RB---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_0LD0RA_1RD0RE_1LF0RG_1LB---_1RE0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_04 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1RC_1LE0LF_---1LF_0LA1LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1LC_1RE0RF_---1RF_0RA1RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_05 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1LF_1RE---_0LF1RG_1RA0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD1RF_1LE---_0RF1LG_1LA0RC_0LE1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_06 : ~halts (TM_from_str "1RB1LA_1LC0LB_1RE0LD_1RC1RA_1LA0RF_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_1LE0RD_1LC1LA_1RA0LF_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1RG_1RA0LF_0LC0LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1LG_1LA0RF_0RC0RG_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA1RD_1RG1RE_1LF1RC_0LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA1LD_1LG1LE_1RF1LC_0RD0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1LE1LB_0RD0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1RE1RB_0LD0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RB0LE_1RG1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LB0RE_1LG1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1713_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LD1LC_1LE0LG_0RF0RE_---1RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RD1RC_1RE0RG_0LF0LE_---1LA_1LA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_13 : ~halts (TM_from_str "1RB1LA_1LC1LD_---1RB_1RA0LE_1RF0LF_0RG0LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_---1LB_1LA0RE_1LF0RF_0LG0RC_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_14 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LA0RD_1RC1LE_0RB0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1RA0LD_1LC1RE_0LB0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA1RD_0RB0LE_---0RC_0RC0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA1LD_0LB0RE_---0LC_0LC0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1LA0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1RA0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_0RA1LE_1LG0LF_---0RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RB_0LA1RE_1RG0RF_---0LD_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1713_19 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LA_1RE1RG_1LF0RG_---0RA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD0RA_1LE1LG_1RF0LG_---0LA_0RF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_20 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RG_1LE1LD_1RF0LE_1RF0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LG_1RE1RD_1LF0RE_1LF0LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_21 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD---_1RE1RB_1LF0LA_0LB1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD---_1LE1LB_1RF0RA_0RB1RG_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_22 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0LF_1RE1RG_0LA0LF_1LF0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD0RF_1LE1LG_0RA0RF_1RF0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_23 : ~halts (TM_from_str "1RB1LA_1RC1LB_1LD0RB_---1LE_1RD1LF_0LG0RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1RD0LB_---1RE_1LD1RF_0RG0LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1713_24 : ~halts (TM_from_str "1RB1LA_1RC1LB_1LD0RB_1LE1LD_0LF0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1RD0LB_1RE1RD_0RF0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
