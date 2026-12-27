(* CTL7D_5066.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5066) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_1LE0LE_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RF_1RE0RE_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_01 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LC_1RE1RA_0LF0RG_0LG1LC_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RC_1LE1LA_0RF0LG_0RG1RC_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_02 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LE_1LE---_1RA1LF_0RG0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RE_1RE---_1LA1RF_0LG0RG_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_03 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LE_1LE---_1RA1LF_0RG0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RE_1RE---_1LA1RF_0LG0RG_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LA1LD_1LD0LE_0RF1LC_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RA1RD_1RD0RE_0LF1RC_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5066_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LG_1LA0LF_1RG0LD_1RE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RG_1RA0RF_1LG0RD_1LE0RA_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_06 : ~halts (TM_from_str "1RB0RE_0RC0LE_0RD1RA_1LE0RE_1LF0LG_0LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_0LD1LA_1RE0LE_1RF0RG_0RA0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_0RD1RA_1LE1RF_1LF0LG_0LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_0LD1LA_1RE1LF_1RF0RG_0RA0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5066_08 : ~halts (TM_from_str "1RB0RE_0RC0RE_0RD0RG_0LD1LE_1RA0LF_0LE1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_0LD0LG_0RD1RE_1LA0RF_0RE1RF_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_09 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LC_1LE0LF_1RA0LD_1LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RC_1RE0RF_1LA0RD_1RC1RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_10 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD1LE_1LB0LG_1RA0LF_1LE0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD1RE_1RB0RG_1LA0RF_1RE0RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_11 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_1LE0LD_0RF0LF_0RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LA_1RE0RD_0LF0RF_0LG0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_12 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1RC_1LE0LA_1RB1LF_0RF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1LC_1RE0RA_1LB1RF_0LF1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_13 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD---_1LA1LG_1RF0LC_0RD1RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD---_1RA1RG_1LF0RC_0LD1LG_0LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_14 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_1LE0LF_1RA0LD_1LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RC_1RE0RF_1LA0RD_1RC1RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5066_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1LD_1LB0RG_0LE1RF_0RD1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1RD_1RB0LG_0RE1LF_0LD1LG_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5066_16 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD1LB_0LG0RE_0RF1RD_0LD---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD1RB_0RG0LE_0LF1LD_0RD---_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_17 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1RD_0LB1LB_0RF0RG_1RA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0RE1LD_0RB1RB_0LF0LG_1LA1LF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_18 : ~halts (TM_from_str "1RB0RE_1LC0LE_---1LD_0RE0LF_1LD1RA_1LD1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_---1RD_0LE0RF_1RD1LA_1RD1RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_19 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD0LB_1RA1LG_1LF0RD_0LC0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD0RB_1LA1RG_1RF0LD_0RC0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_20 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE0LD_0LB0LD_1RA0RF_0RE1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LE0RD_0RB0RD_1LA0LF_0LE1LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_21 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE0LD_0LB0LD_1RA0RF_0RE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LE0RD_0RB0RD_1LA0LF_0LE1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5066_22 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5066_23 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LB_1LE0LC_1RF0RF_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RB_1RE0RC_1LF0LF_0LG0LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5066_24 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1LE0LG_1RB1LC_1RA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RF0RD_1RE0RG_1LB1RC_1LA0LC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
