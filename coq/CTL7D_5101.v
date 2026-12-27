(* CTL7D_5101.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_00 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_1RG0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_1LG0LB_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_01 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LA_1LE0LD_1RA0LB_0RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RA_1RE0RD_1LA0RB_0LG0LB_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_02 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LA_1LE0LD_1RA0LB_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RA_1RE0RD_1LA0RB_1LG0LB_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_03 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LA_1LE0LD_1RA0LB_1RG0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RA_1RE0RD_1LA0RB_1LG0LB_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_04 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LF_1LE0LD_1RA0LB_0RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RF_1RE0RD_1LA0RB_0LG0LB_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_05 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LF_1LE0LD_1RA0LB_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RF_1RE0RD_1LA0RB_1LG0LB_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_06 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD0RF_1RF1LE_---1LD_1RG0LB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0RD0LF_1LF1RE_---1RD_1LG0RB_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD1RG_1LA0LE_1LF1LA_0RC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RD1LG_1RA0RE_1RF1RA_0LC0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5101_08 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0RD_1RE0RA_0LA0LE_1RG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0LD_1LE0LA_0RA0RE_1LG---_1RE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_09 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0RG_---1LE_1RG1LF_0LB0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD0LG_---1RE_1LG1RF_0RB0RD_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_10 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RE_0RB0LE_1LC0LE_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LE_0LB0RE_1RC0RE_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_11 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1RC_---0LE_1RA1LE_0RC0LG_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD1LC_---0RE_1LA1RE_0LC0RG_0LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5101_12 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD---_0RE0LE_0LA1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD---_0LE0RE_0RA1LE_1RG0LF_0RG1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_13 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_0LC1LC_0RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1LA0RC_0RC1RC_0LD0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_14 : ~halts (TM_from_str "1RB1RG_0LC0LC_0LD1LB_0RE1LC_1RF1RA_1LD0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RC_0RD1RB_0LE1RC_1LF1LA_1RD0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_15 : ~halts (TM_from_str "1RB1RG_0LC0LD_0RA0RD_1LE0RG_0LF0LE_1LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_0LA0LD_1RE0LG_0RF0RE_1RC0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_16 : ~halts (TM_from_str "1RB1RG_0LC0LD_0RF0RD_1LE0RG_0LB0LE_1LC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_0LF0LD_1RE0LG_0RB0RE_1RC1LG_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_17 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RA0RD_1LE0RC_0LF0LE_1RC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LA0LD_1RE0LC_0RF0RE_1LC0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5101_18 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0RC_1LE0RE_0LF0LE_1RA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LD0LC_1RE0LE_0RF0RE_1LA1LD_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_19 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF1LD_0LE0LD_1LC1LD_0RA1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF1RD_0RE0RD_1RC1RD_0LA1LF_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_20 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RE0LD_1LC0LF_0RA1RA_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LE0RD_1RC0RF_0LA1LA_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_21 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LF1RD_0RE1RA_1RC0RB_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RF1LD_0LE1LA_1LC0LB_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_22 : ~halts (TM_from_str "1RB1RG_0LC1LB_---1LD_1LE0RF_1RD0LB_0LE1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_---1RD_1RE0LF_1LD0RB_0RE1LG_0LF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5101_23 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RF0RD_1LE1RA_0LB0LE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_0LF0LD_1RE1LA_0RB0RE_1LG0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5101_24 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
