(* CTL7D_5366.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5366) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5366_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD1RC_0LE0LC_0RF0RA_1RA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD1LC_0RE0RC_0LF0LA_1LA1LF_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5366_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD1RC_1RA0LC_0RF0RA_1RA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD1LC_1LA0RC_0LF0LA_1LA1LF_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_02 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD1RF_0LB0LE_0RA0LD_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD1LF_0RB0RE_0LA0RD_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_03 : ~halts (TM_from_str "1RB1RE_1RC0LB_1RD0LG_0RE0RG_1LE1LF_0LA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_1LD0RG_0LE0LG_1RE1RF_0RA0RE_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_04 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD1RF_0RB0LA_0LB---_0LG0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD1LF_0LB0RA_0RB---_0RG0LG_0LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5366_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD---_0LE1LD_1RF1LG_1RG0LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD---_0RE1RD_1LF1RG_1LG0RA_1RD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5366_06 : ~halts (TM_from_str "1RB1RE_1RC0RD_0LD0RF_1RG1LA_---0LF_0LG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_0RD0LF_1LG1RA_---0RF_0RG1RF_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LC_1RE1RC_---0RF_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RC_1LE1LC_---0LF_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5366_08 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RA_1RG1LC_1LE0LF_0LC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LA_1LG1RC_1RE0RF_0RC0LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_09 : ~halts (TM_from_str "1RB1RF_0LB0RC_0LD---_1LE1RD_0LF0LD_1RG0RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_0RD---_1RE1LD_0RF0RD_1LG0LA_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_10 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF0RD_1LE---_0LB1RC_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF0LD_1RE---_0RB1LC_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_11 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LA_1LD1LE_0LA1RG_1LF0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD0RA_1RD1RE_0RA1LG_1RF0RE_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_12 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LA_1LE0LE_1RA---_1LC0LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_0LD1RA_1RE0RE_1LA---_1RC0RF_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_13 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LD_1RE1LG_---0RA_1RC1RE_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RD_1LE1RG_---0LA_1LC1LE_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_14 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RF0LD_1LE0RA_1LB1LE_0RA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LF0RD_1RE0LA_1RB1RE_0LA0LD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5366_15 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RD1RC_1LE0RC_---0LF_1LB0LD_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LD1LC_1RE0LC_---0RF_1RB0RD_1RF1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5366_16 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD1LB_1RA1RC_1RA0LF_0LB0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LD1RB_1LA1LC_1LA0RF_0RB0LG_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_17 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LD_1LE0LF_1RF0LF_1LB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RD_1RE0RF_1LF0RF_1RB1LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_18 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RF0LD_1LE0RG_1LB0RB_0RA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LF0RD_1RE0LG_1RB0LB_0LA0LD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_19 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RF0LD_1LE0RA_1LB0RB_0RA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0LF0RD_1RE0LA_1RB0LB_0LA0LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_20 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RF0LD_1LE0RA_1LB1LE_0RA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0LF0RD_1RE0LA_1RB1RE_0LA0LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_21 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LD1LC_1RE0LG_---1RA_0LE0RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1RD1RC_1LE0RG_---1LA_0RE0LA_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5366_22 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LC1LA_0RE0LB_1RA1LF_1RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RC1RA_0LE0RB_1LA1RF_1LG0RE_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5366_23 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_0LB1LD_1RA0LA_1RE0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_0RB1RD_1LA0RA_1LE0LC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5366_24 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LE_1LC0RA_1LC1LE_0RG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0RE_1RC0LA_1RC1RE_0LG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
