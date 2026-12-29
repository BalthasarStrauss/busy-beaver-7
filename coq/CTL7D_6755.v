(* CTL7D_6755.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6755) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6755_00 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RC1LA_0RG1RE_0RF0LB_1LG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LC1RA_0LG1LE_0LF0RB_1RG---_0LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6755_01 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RF1RE_0RC0LB_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LF1LE_0LC0RB_0LA1LG_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6755_02 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1LD---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1RD---_0LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6755_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1LG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1RG---_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6755_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1RD---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1LD---_0LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_05 : ~halts (TM_from_str "1RB1RD_1LC0LC_---1RA_1LE0RF_1LE1LA_---0RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_---1LA_1RE0LF_1RE1RA_---0LG_0LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_06 : ~halts (TM_from_str "1RB1RD_1LC0LC_0LG1RA_1LE0RF_1LE1LA_---0RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0RG1LA_1RE0LF_1RE1RA_---0LG_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6755_07 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RE1LD_0RB1RG_1RA0RF_0RC0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LE1RD_0LB1LG_1LA0LF_0LC0RB_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6755_08 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LF1LD_1LA0RE_1LC1RA_1LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1RF1RD_1RA0LE_1RC1LA_1RD0RG_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RD0LB_1LB1RA_1LD1RF_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LD0RB_1RB1LA_1RD1LF_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LC1LD_1RE1RB_1RB0LA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RC1RD_1LE1LB_1LB0RA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_11 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RF1RG_---1LB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LF1LG_---1RB_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE0LD_1LB1RF_1RA1LB_0RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RE0RD_1RB1LF_1LA1RB_0LG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_---0RA_1RE0LA_1LF1LC_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_---0LA_1LE0RA_1RF1RC_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LA0RD_1RA0LE_0RB0LC_0RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RA0LD_1LA0RE_0LB0RC_0LD0LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_15 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_0LE0RC_1RF0LA_1RA1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LF1RD_0RE0LC_1LF0RA_1LA1RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_16 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_1RB0RE_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_1LB0LE_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_17 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LD_1RB1RE_0LG0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RD_1LB1LE_0RG0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_18 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LC1LA_0RG0RE_---0LF_0RD1RA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RC1RA_0LG0LE_---0RF_0LD1LA_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_19 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0LC0RE_---0RF_0RC0LG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0RC0LE_---0LF_0LC0RG_0LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_20 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RE0LA_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LE0RA_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_21 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_1RA0RE_---0RF_0RC0LC_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_1LA0LE_---0LF_0LC0RC_0RD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_22 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD0RA_0RB0LE_1LD0RF_0RA---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD0LA_0LB0RE_1RD0LF_0LA---_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_23 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD0RA_0RB0LE_1LD0RF_1RD---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD0LA_0LB0RE_1RD0LF_1LD---_1RB1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6755_24 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1LA_1LC0RE_---0RF_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1RA_1RC0LE_---0LF_0LC0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
