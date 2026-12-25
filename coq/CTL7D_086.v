(* CTL7D_086.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 86) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RG_1LB1RA_0LF---_1RF0RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD1LG_1RB1LA_0RF---_1LF0LG_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_01 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0RC_0LE0RC_1RF1LF_0LB1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0LC_0RE0LC_1LF1RF_0RB1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_02 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD0LE_1LC1LE_0LF1RA_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD0RE_1RC1RE_0RF1LA_0LA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_03 : ~halts (TM_from_str "1RB0RB_0RC1LB_0RD1RD_1RE0LG_1RF1RA_1LD1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RB_0LD1LD_1LE0RG_1LF1LA_1RD1RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_04 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RA_1LA0LF_1RC0LE_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1RD0LA_1RA0RF_1LC0RE_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_05 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RA_1LA0LF_1RC0LE_0LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1RD0LA_1RA0RF_1LC0RE_0RA1RG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_06 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1LE---_1RA0LF_0LG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1RD0LF_1RE---_1LA0RF_0RG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_07 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LC0LD_1RE0RC_1RF0RA_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RC0RD_1LE0LC_1LF0LA_---0RG_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_086_08 : ~halts (TM_from_str "1RB0RB_0RC1RC_1LD0RE_1LE0LC_1LF1RA_0LG---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LC_1RD0LE_1RE0RC_1RF1LA_0RG---_0RA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_09 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0RD_0LE---_1RA0LF_1RA0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0LD_0RE---_1LA0RF_1LA0RG_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_10 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LC1LD_0LE0LD_1RF1RB_1RE0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1LC_1RC1RD_0RE0RD_1LF1LB_1LE0LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_11 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE0LD_0RB1LG_1RA0RG_0RG---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE0RD_0LB1RG_1LA0LG_0LG---_1LE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_12 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD0LB_1RE1LE_0RC1RF_---0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RD0RB_1LE1RE_0LC1LF_---0LG_0LA0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_086_13 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1LB_0RE0LF_1LF1RA_1LD1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD1RB_0LE0RF_1RF1LA_1RD1RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_086_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD1LB_1RC0LE_1LD1LG_1LE1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RD1RB_1LC0RE_1RD1RG_1RE1LA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_15 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LE1LD_1LC1RF_0LF0LD_1RF0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RE1RD_1RC1LF_0RF0RD_1LF0LA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_16 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_086_17 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LD0LB_0LE1RF_1RE0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RD0RB_0RE1LF_1LE0RB_1LG0RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_086_18 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LD0LB_0LE1RF_1RE0LD_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RD0RB_0RE1LF_1LE0RD_0RB1LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_19 : ~halts (TM_from_str "1RB0RB_1LC1LG_0RC0LD_1LE1LB_1RF0RC_---0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0LC0RD_1RE1RB_1LF0LC_---0LG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_086_20 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA0LD_1LE0RB_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA0RD_1RE0LB_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_086_21 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA0LD_1LE1RG_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA0RD_1RE1LG_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_22 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LE0LD_0RB1LF_1RA0RF_1RE0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RE0RD_0LB1RF_1LA0LF_1LE0RG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RA0LD_0LB0LF_0RD0LG_1RC1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LA0RD_0RB0RF_0LD0RG_1LC1RD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_086_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LE0LD_1LE0LG_1LA0LB_0RB0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RE0RD_1RE0RG_1RA0RB_0LB0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
