(* CTL7D_5028.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5028) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5028_00 : ~halts (TM_from_str "1RB0RC_1LB1RC_0LG0LD_0RF0LE_1LD1LE_1RA0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_0RG0RD_0LF0RE_1RD1RE_1LA0RG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_01 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0LG_1RA1RC_1RE1LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0RG_1LA1LC_1LE1RA_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_02 : ~halts (TM_from_str "1RB0RC_1LC0LB_0RF0RD_---1RE_1LF0LE_0LB1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_0LF0LD_---1LE_1RF0RE_0RB1LG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LD0LB_0RA0LE_1LB0RF_1RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0RD0RB_0LA0RE_1RB0LF_1LE0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5028_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LA0LD_1LE1LG_1RA0LF_0LD1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RA0RD_1RE1RG_1LA0RF_0RD1LD_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD1LC_1RE1LG_---1RF_1RB0LD_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD1RC_1LE1RG_---1LF_1LB0RD_0RD1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD1RA_0LD1LE_1LF0RG_1RA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD1LA_0RD1RE_1RF0LG_1LA1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5028_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD0LD_0RE0LC_0LB1RA_0RC1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD0RD_0LE0RC_0RB1LA_0LC1LG_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE1LE_1RA1LF_1LE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE1RE_1LA1RF_1RE1LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD1LB_---0LE_1RG0LF_1LA1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LD1RB_---0RE_1LG0RF_1RA1RF_0LA1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_10 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE1RF_---0LC_1RB1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE1LF_---0RC_1LB1LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_11 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RD1LB_---1RE_0RD1RF_1RA0RA_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0LD1RB_---1LE_0LD1LF_1LA0LA_0RB1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD1RC_0LF0LE_0RF1LB_1LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD1LC_0RF0RE_0LF1RB_1RA1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LE_1RF1LD_1RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RC0RE_1LF1RD_1LF1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5028_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE1LD_0LF0LG_1RA1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LF0RD_1RE1RD_0RF0RG_1LA1LA_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5028_15 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE1LD_0LF1LG_1RA1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LF0RD_1RE1RD_0RF1RG_1LA1LA_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_16 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0LF_1LA0LD_1RA1RG_0RB1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD0RF_1RA0RD_1LA1LG_0LB1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_17 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RC_1LA0LE_1LA0LD_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LC_1RA0RE_1RA0RD_1LA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_18 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RC_1LA0LE_1LA0LD_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LC_1RA0RE_1RA0RD_1LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_19 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_1LB0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_1RB0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_20 : ~halts (TM_from_str "1RB0RD_0RC1LD_0RD0LF_1LE1RA_1LC1LD_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_0LD0RF_1RE1LA_1RC1RD_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5028_21 : ~halts (TM_from_str "1RB0RD_1LC---_0LE0LD_1RC0RG_0LF1LF_1LD0LA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RE0RD_1LC0LG_0RF1RF_1RD0RA_1LA1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_22 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0LD_1LC1LF_1RA0RC_0LG0RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE0RD_1RC1RF_1LA0LC_0RG0LF_1RB0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5028_23 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE0RG_1LC0RF_1RG---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RB_1LE0LG_1RC0LF_1LG---_1RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5028_24 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD1LA_1LF1RE_0RF0RD_0RG---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LD1RA_1RF1LE_0LF0LD_0LG---_0RD1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
