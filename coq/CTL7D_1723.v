(* CTL7D_1723.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1723) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0LA_0RA0RE_0LG0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0RA_0LA0LE_0RG0LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_01 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LC_1RE1RB_0LA0RC_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RC_1LE1LB_0RA0LC_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB---_0LA1RE_1RD1RG_0LE0LB_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB---_0RA1LE_1LD1LG_0RE0RB_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_03 : ~halts (TM_from_str "1RB1LF_1RC0LF_0LD1LE_0LA1LD_1LG0RA_1RE0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0RD1RE_0RA1RD_1RG0LA_1LE0LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0LD_0LB1LE_1LA1LC_1RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0RD_0RB1RE_1RA1RC_1LG0RB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1723_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RE_1LG1LE_1RD1LA_1RG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LE_1RG1RE_1LD1RA_1LG0RD_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RF_0RA1LE_1LC0LA_1LD0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD0LF_0LA1RE_1RC0RA_1RD0RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_08 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RG_0LE1RE_1LA1RE_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0LG_0RE1LE_1RA1LE_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_09 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RA_1RE1RC_1LA0LE_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD1LA_1LE1LC_1RA0RE_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_10 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RG_1LB1RD_1LB0LA_0RB0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LG_1RB1LD_1RB0RA_0LB0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_11 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1RE1LD_---1LA_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1LE1RD_---1RA_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1723_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1LE_0RF1LC_1LD0LC_---1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1RE_0LF1RC_1RD0RC_---1LG_0LF1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_13 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1LE_1LB1RB_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1RE_1RB1LB_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_16 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1LE1RG_1RA0LF_1RB0LE_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1RE1LG_1LA0RF_1LB0RE_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_17 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1RC_1RE0LG_1RF0RD_1LD1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LD1LC_1LE0RG_1LF0LD_1RD1LB_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1723_18 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RF1LD_1RB0LA_0RB1RA_1LB---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_0LF1RD_1LB0RA_0LB1LA_1RB---_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_19 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LB1LA_0LE0LD_1RE1RF_1LC0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RB1RA_0RE0RD_1LE1LF_1RC0LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1723_20 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LD_1LC1RE_0RB1LF_---0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RA1RD_1RC1LE_0LB1RF_---0RD_0RF0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_21 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE1LD_1LA0RA_0RC1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE1RD_1RA0LA_0LC1LE_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1723_22 : ~halts (TM_from_str "1RB1LG_0LC1RG_1RD1LD_1LE0LC_0RF1LD_---0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LG_1LD1RD_1RE0RC_0LF1RD_---0LA_1LF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_23 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1RE1RA_1LC0LE_1RD1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1LE1LA_1RC0RE_1LD1RG_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1723_24 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1LC_0RE1RD_1LF0LA_1LA0LC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1RC_0LE1LD_1RF0RA_1RA0RC_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
