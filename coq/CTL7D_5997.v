(* CTL7D_5997.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5997) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RE_1RC1LD_---1RA_0RE1LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LE_1LC1RD_---1LA_0LE1RF_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_1LE---_0RC0LF_1LA1LD_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_1RE---_0LC0RF_1RA1RD_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RF_1LE0LA_0LA0LD_0RB---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LF_1RE0RA_0RA0RD_0LB---_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_03 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RA_1LF0LC_0LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LA_1RF0RC_0RG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1RF1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_1LF1LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_1LC0RD_0LC1LF_1RF0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1RA_1RC0LD_0RC1RF_1LF0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA1LB_0LB0RE_1RF0RF_1LC1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RA1RB_0RB0LE_1LF0LF_1RC1LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1RA1LC_---1LF_0RA1LA_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1LA1RC_---1RF_0LA1RA_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_08 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RF0LA_1RB1RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1LG1RE_0LF0RA_1LB1LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5997_09 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RE_---0RE_0RA1LF_0LE0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LE_---0LE_0LA1RF_0RE0RG_0RE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_10 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_1RE1LD_1RF0RF_1RA0LE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_1LE1RD_1LF0LF_1LA0RE_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_11 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD1LB_---1LE_0RA0LF_1LA1LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_0RD1RB_---1RE_0LA0RF_1RA1RC_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_12 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RD_1LF0LE_0LC1LE_0RB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LD_1RF0RE_0RC1RE_0LB1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1LF_1RE1RF_1LD---_0RB1LA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1RF_1LE1LF_1RD---_0LB1RA_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_1LE0LF_0RA0LD_---0RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LG_1RE0RF_0LA0RD_---0LC_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_15 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1LC_1LA1LE_---0LD_1LA1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD1RC_1RA1RE_---0RD_1RA1LA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1LC_1LA1LE_---0RC_1LA1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD1RC_1RA1RE_---0LC_1RA1LA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_17 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1LD_0LB0LG_1LA0LC_1LC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RE1RD_0RB0RG_1RA0RC_1RC1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5997_18 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE0LD_1RC1RF_1RG0LF_1RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1RE0RD_1LC1LF_1LG0RF_1LD0RE_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_0RE1RF_1LA1LB_1LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF1RD_0LE1LF_1RA1RB_1RE0RG_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_20 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RA_1LE1LA_1RF0LF_1LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD0LA_1RE1RA_1LF0RF_1RC1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_21 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE0RF_1LA1LF_1LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE0LF_1RA1RF_1RG0RC_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_22 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0LG_1LE0LD_1LA0LC_0RA1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_0RD0RG_1RE0RD_1RA0RC_0LA1RA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5997_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LE_1LF0LG_1LC0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1RE_1RF0RG_1RC0LE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5997_24 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_1LE0RD_1LB0LG_1RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0LA0RD_1RE0LD_1RB0RG_1LA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
