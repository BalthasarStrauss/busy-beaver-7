(* CTL7D_5210.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5210) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB---_0RD1RG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB---_0LD1LG_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RE0LD_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1LE0RD_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RE0LE_1LB0LE_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1LE0RE_1RB0RE_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0LE1LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0RE1RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA1LD_1LE0RC_0LC0LE_---0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA1RD_1RE0LC_0RC0RE_---0LG_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LG0LD_0RE0LF_1RA---_1LB0RG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RG0RD_0LE0RF_1LA---_1RB0LG_0RE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RA_1LE0LB_1RA1LB_0LC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LA_1RE0RB_1LA1RB_0RC0LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_07 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0RA_1LA0LE_0RC0LF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0LA_1RA0RE_0LC0RF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5210_08 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LB_1RF0LC_1RG0LF_1LE0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RB_1LF0RC_1LG0RF_1RE0LD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5210_09 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0RC_1LE0RE_0LF0LE_1RA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LD0LC_1RE0LE_0RF0RE_1LA0LB_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5210_10 : ~halts (TM_from_str "1RB1RG_0LC1RE_---0RD_1LE0RA_1LF1LG_0RA0LE_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_---0LD_1RE0LA_1RF1RG_0LA0RE_1LC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_11 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RF_0LE0RF_1LF0LD_0RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LF_0RE0LF_1RF0RD_0LA0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5210_12 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RB_0LE1LA_0RA0RF_0LC---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LB_0RE1RA_0LA0LF_0RC---_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_13 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LC_1LE0LB_1RF0RA_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RC_1RE0RB_1LF0LA_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5210_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LE0LD_0LC1LD_1RF1RE_1RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RE0RD_0RC1RD_1LF1LE_1LA1RG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_15 : ~halts (TM_from_str "1RB1RG_1LC0LG_---0LD_0LE0LB_1RF1LD_1RF1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_---0RD_0RE0RB_1LF1RD_1LF1RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_16 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LF1LD_0RE---_0RA0LC_1LE0RE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RF1RD_0LE---_0LA0RC_1RE0LE_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_0RE0LD_1LF1RC_1LB0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LA0RD_0LE0RD_1RF1LC_1RB0LC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5210_18 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LE0LD_0LC1LD_1RF1RE_1RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RE0RD_0RC1RD_1LF1LE_1LA1RG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5210_19 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RE1LD_1LB0LD_0RA1RF_---1RD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LE1RD_1RB0RD_0LA1LF_---1LD_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_20 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_---0RF_1RA0RB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_---0LF_1LA0LB_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_21 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5210_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_0LC1LD_1RF1RE_1RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0RD_0RC1RD_1LF1LE_1LA1RG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5210_23 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RF_1LE1LB_0LB1RC_---1RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LF_1RE1RB_0RB1LC_---1LA_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
