(* CTL7D_517.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 517) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RD0LB_1LA1RC_0LF1RF_1LG---_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0LD0RB_1RA1LC_0RF1LF_1RG---_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA0LF_1RC1RB_0RG0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD0RB_1LA0RF_1LC1LB_0LG0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD1LB_0RE---_1RA1LF_0LE0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD1RB_0LE---_1LA1RF_0RE0RG_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LF0LD_0LE0LC_1RA1LA_0LG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RF0RD_0RE0RC_1LA1RA_0RG0RC_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LD_0LC0RF_1LC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA0RD_1RB0RD_0RC0LF_1RC1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LB0LD_1LE1LG_1LF1LB_1RA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RB0RD_1RE1RG_1RF1RB_1LA1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_517_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC1LG_1RA0LB_0LG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE1RD_0RC1RG_1LA0RB_0RG0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF0LD_1LE0LG_0RB0LB_1RA0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RF0RD_1RE0RG_0LB0RB_1LA0LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0LF_0LC1LG_1RC1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA0RD_1RE0RF_0RC1RG_1LC1RA_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD1LB_0LC1RE_1RG1RF_0RD1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LD1RB_0RC1LE_1LG1LF_0LD1RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_0LC0LA_1RA---_1RA0RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LE0RD_0RC0RA_1LA---_1LA0LG_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_11 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD0LB_0RA0LF_0RD0LF_0LG---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0RD0RB_0LA0RF_0LD0RF_0RG---_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_12 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RD0LB_1LA1RC_1LF1RA_---0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LD0RB_1RA1LC_1RF1LA_---0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_13 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RD0LB_1LA1RC_1LG1RF_0LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LD0RB_1RA1LC_1RG1LF_0RC0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_14 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RD1LB_1RA1RD_1LG1LF_0LA0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LD1RB_1LA1LD_1RG1RF_0RA0RE_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_517_15 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE1RD_1LB1LE_1RF0LD_0LG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RE1LD_1RB1RE_1LF0RD_0RG1LA_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_16 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LA1RD_0RB1LE_---0LF_1RG0LD_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_0RA1LD_0LB1RE_---0RF_1LG0RD_0LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_17 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RF0LD_1LE1LB_0LC1RC_1LB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_0LF0RD_1RE1RB_0RC1LC_1RB1RA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1LA1LE_1LB0LF_1LD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1RA1RE_1RB0RF_1RD0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1RB_1LF0LC_1LB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1LB_1RF0RC_1RB1RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1RB_1LF0LC_1LC1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1LB_1RF0RC_1RC1RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1RD_1LF0LC_1LB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1LD_1RF0RC_1RB1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_1RE1LD_1LB0LF_---1LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA1RD_1LE1RD_1RB0RF_---1RG_1RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_517_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0LE1LB_0LF0LE_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0RE1RB_0RF0RE_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_517_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LE1LF_1RA1LC_1LD0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RG0RD_1RE1RF_1LA1RC_1RD0RF_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
