(* CTL7D_646.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 646) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LA1LD_0LE---_1RF0RA_0RB0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RA1RD_0RE---_1LF0LA_0LB0LF_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD1LB_1LE1LC_1RA0RF_---1RE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD1RB_1RE1RC_1LA0LF_---1LE_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE1LD_1LB1RF_1RF0LG_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE1RD_1RB1LF_1LF0RG_0LA0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_0LA0LA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_0RA0RA_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_0LA0LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_0RA0RA_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_0LA0RC_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_0RA0LC_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_0LA0RC_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_0RA0LC_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_07 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_0LA1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_0RA1LG_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_0LG0LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_0RG0RA_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_1LG0LA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_1RG0RA_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_1RC0LA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_1LC0RA_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_646_11 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD0LB_1RA0LF_0RA0RD_0LA---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD0RB_1LA0RF_0LA0LD_0RA---_0RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_646_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD0LB_1RA0LF_0RA0RD_0LA---_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD0RB_1LA0RF_0LA0LD_0RA---_0RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LE0LD_1LB---_1RF0LB_0RF0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RE0RD_1RB---_1LF0RB_0LF0LA_0RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_14 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LE0LD_1LB---_1RF0LB_0RF0RA_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RE0RD_1RB---_1LF0RB_0LF0LA_0RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_15 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0LD_1LB1LE_1RF1LC_1LD1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA0RD_1RB1RE_1LF1RC_1RD1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_16 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD1LD_1LB1LA_1LB1RF_1LF1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LD1RD_1RB1RA_1RB1LF_1RF1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_646_17 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE0LD_1LE---_0LB0RF_0RA0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LE0RD_1RE---_0RB0LF_0LA0RB_0RA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_646_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1LB_1RA0LF_1LG0LB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1RB_1LA0RF_1RG0RB_0LC1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_19 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LD_1LA0LB_1LF0RD_0LG---_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RD_1RA0RB_1RF0LD_0RG---_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_646_20 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LE0LD_1LA1RF_0RB1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1RE0RD_1RA1LF_0LB1RG_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_646_21 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1RE0LF_1RA0RC_1LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1LE0RF_1LA0LC_1RG0RD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_646_22 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB0LG_1RF0LB_0RA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB0RG_1LF0RB_0LA1LB_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_646_23 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA0LE_1LC0RF_0LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA0RE_1RC0LF_0RA1LG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_646_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LG0LD_1LA0LE_1LC0RF_0LA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RG0RD_1RA0RE_1RC0LF_0RA---_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
