(* CTL7D_5341.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5341) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_00 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0LD_---0RE_0LF1LC_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1RA0RD_---0LE_0RF1RC_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_01 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD1RG_0LE0RG_1LF0LA_1LC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1LD1LG_0RE0LG_1RF0RA_1RC1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_02 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RG_1LF0LE_1RA1LF_1LB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD0LG_1RF0RE_1LA1RF_1RB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_03 : ~halts (TM_from_str "1RB0RE_0LC1RE_0RA1LD_0LC1LF_1RA0LC_1LG0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0LA1RD_0RC1RF_1LA0RC_1RG0LB_---1LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_04 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD0RB_1RE1LB_---0RF_1RA1RG_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD0LB_1LE1RB_---0LF_1LA1LG_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RD0LB_0RA1RD_1LF0LB_1LC---_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LD0RB_0LA1LD_1RF0RB_1RC---_1LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_06 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RA0LD_0RB0LF_0LE0RF_0LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1LA0RD_0LB0RF_0RE0LF_0RG0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5341_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE0LC_1RA0RD_1RB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_1LE0RC_1LA0LD_1LB0LG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5341_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1RC0LE_1RA0LF_1LE0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_1LC0RE_1LA0RF_1RE0RG_1LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5341_09 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1RC0LE_1RA0LF_1LE0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_1LC0RE_1LA0RF_1RE0RG_1LD0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_10 : ~halts (TM_from_str "1RB0RF_0LC1LF_1RE0RD_1LB1RF_1RC0RG_1RB0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_1LE0LD_1RB1LF_1LC0LG_1LB0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5341_11 : ~halts (TM_from_str "1RB0RF_0LC1RF_0LD0RB_1LE0RD_0LF1LG_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_0RD0LB_1RE0LD_0RF1RG_0LA0RA_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5341_12 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LD1LC_0RE1LC_1RA---_0RB1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_0RD1RC_0LE1RC_1LA---_0LB1RE_1RF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_13 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_14 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RE_1RA0RD_0LB1LE_---1RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LE_1LA0LD_0RB1RE_---1LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_15 : ~halts (TM_from_str "1RB0RF_1LB1RC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_16 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LC_1LE0LA_1RA0LB_0RC1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RC_1RE0RA_1LA0RB_0LC1LG_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_17 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LA1LD_0RB0LG_1RD1RB_---1RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RA1RD_0LB0RG_1LD1LB_---1LG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_18 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD1LC_0RE0LC_0RA1RE_---0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD1RC_0LE0RC_0LA1LE_---0LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_19 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD1LC_0RE1LF_0RA1RE_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD1RC_0LE1RF_0LA1LE_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5341_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE1LB_1LA1RG_1LD0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE1RB_1RA1LG_1RD0RC_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_21 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0LC_0RA0LC_1RA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RB_0RE0RC_0LA0RC_1LA0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LB_1LF0LG_1RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RB_1RF0RG_1LA0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LB_1LF1LG_1RA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RB_1RF1RG_1LA0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5341_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LB_1LF1RE_1RA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RB_1RF1LE_1LA1RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
