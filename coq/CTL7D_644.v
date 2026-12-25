(* CTL7D_644.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 644) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1RB0LB_1RF0RB_1RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_1LB0RB_1LF0LB_1LA0LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1RD_1LG1RE_1LB1RF_0RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1LD_1RG1LE_1RB1LF_0LA0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_02 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE0LD_1LB1RF_1RA1LE_0RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE0RD_1RB1LF_1LA1RE_0LG---_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_---1LB_1RF0RC_0RA1LG_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1LD_---1RB_1LF0LC_0LA1RG_0RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_04 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1RD_---1RE_1LB1RG_0LF0RA_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1LD_---1LE_1RB1LG_0RF0LA_0RG1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_05 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD0LB_1RD1LA_1RG1RF_0RE---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD0RB_1LD1RA_1LG1LF_0LE---_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_06 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LB_1RD1RA_1LG0RF_0RG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD1RB_1LD1LA_1RG0LF_0LG0LC_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_07 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD0LB_1RA1RD_1RG0RF_1LD---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD0RB_1LA1LD_1LG0LF_1RD---_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_644_08 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD0LC_1RA0LB_1RF0RE_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RD0RC_1LA0RB_1LF0LE_1LD1LG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_09 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE1LD_0LB0RC_0RF1RD_---0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RE1RD_0RB0LC_0LF1LD_---0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_10 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_11 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_12 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_13 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_1LB1LG_0RC1RF_0RE0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA0RD_1RB1RG_0LC1LF_0LE0RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_14 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0RB_1LB1LG_1LF1RE_0LB0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA0LB_1RB1RG_1RF1LE_0RB0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_15 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_16 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_17 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_18 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_644_19 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RB0LB_1LB1LE_1RF1LG_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LB0RB_1RB1RE_1LF1RG_1LA0LF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_21 : ~halts (TM_from_str "1RB0RE_1LC0LE_---1RD_1RF1LB_1RD0LD_1LG0LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_---1LD_1LF1RB_1LD0RD_1RG0RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_22 : ~halts (TM_from_str "1RB0RE_1LC0LE_---1RD_1RF1LB_1RD0LD_1LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_---1LD_1LF1RB_1LD0RD_1RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_644_23 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RB0LD_1RA0LC_1RB0RF_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LB0RD_1LA0RC_1LB0LF_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_644_24 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RC1LD_1RA1LB_0LF1RA_1LG1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LC1RD_1LA1RB_0RF1LA_1RG1RB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
