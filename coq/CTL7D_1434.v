(* CTL7D_1434.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1434) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_00 : ~halts (TM_from_str "1RB1RC_0RC1RB_1RD1RF_1LE---_0LF1LE_1RA0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1LD1LF_1RE---_0RF1RE_1LA0RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_01 : ~halts (TM_from_str "1RB1RC_0RC1RC_1LD0RD_0LA0LE_1RA1LF_1LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LC_1RD0LD_0RA0RE_1LA1RF_1RD1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1434_02 : ~halts (TM_from_str "1RB1RC_0RC1RD_1RD1RG_1LE0RA_1RA0LF_0LE1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_1LD1LG_1RE0LA_1LA0RF_0RE1RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_03 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE1RA_1LG0RF_0LD---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LA_0RE1LA_1RG0LF_0RD---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1434_04 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RG_0LB---_1LF0RB_1RA0LF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LG_0RB---_1RF0LB_1LA0RF_1LF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1434_05 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD1LF_0LE0RB_1LC0LE_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD1RF_0RE0LB_1RC0RE_1LG1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1434_06 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD1LF_1LB0RB_1LC0LE_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD1RF_1RB0LB_1RC0RE_1LG1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_07 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0LF_1RE0LC_1RF0RD_1LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0RF_1LE0RC_1LF0LD_1RC0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_08 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_09 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_10 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_11 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1RA_0RA0LE_0LA0LE_0RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1LA_0LA0RE_0RA0RE_0LB0LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_12 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1RC_0LA1LE_1LA0LD_1RG0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1LC_0RA1RE_1RA0RD_1LG0LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_13 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_14 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_15 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_16 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_17 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_18 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_19 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_20 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_21 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---0RC_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_22 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_23 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1434_24 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
