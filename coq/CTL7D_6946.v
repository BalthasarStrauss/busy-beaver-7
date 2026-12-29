(* CTL7D_6946.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6946) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RA_1LE0LE_1LF1LD_1RC---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0LA_1RE0RE_1RF1RD_1LC---_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_01 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF---_1LC0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF---_1RC0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_02 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_1LD0RF_0LA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_1RD0LF_0RA0LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_03 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RE0LD_1RC1LA_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LE0RD_1LC1RA_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_04 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RF0LD_1RE1LA_0RE0RC_1LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LF0RD_1LE1RA_0LE0LC_1RD0RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF1LD_1RE1LG_1RC0RE_---1RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RF1RD_1LE1RG_1LC0LE_---1LA_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD1RC_1LA1RE_0RF---_1RD0LD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LD1LC_1RA1LE_0LF---_1LD0RD_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_1LE0LB_1LB---_0RA0LB_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF0RD_1RE0RB_1RB---_0LA0RB_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_08 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LA0RD_1LF0RC_---0LD_1RC0LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RA0LD_1RF0LC_---0RD_1LC0RF_0LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_09 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LF0RD_---0RE_1LB1RG_0LA1LG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RF0LD_---0LE_1RB1LG_0RA1RG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LC_0RE1RA_1RF0RA_1LA---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1RC_0LE1LA_1LF0LA_1RA---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6946_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD---_0LE1RE_0RF1LE_0RA1RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD---_0RE1LE_0LF1RE_0LA1LA_1LF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_12 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LG1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LD0LD_0RE0LB_0RE1RF_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_0RD0RD_0LE0RB_0LE1LF_1LA0LG_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6946_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1LE1RF_0LF0LG_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_1RE1LF_0RF0RG_1RG---_0LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6946_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LF_1RC1RD_0LG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1RF_1LC1LD_0RG1RD_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6946_16 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0RC_0RF1LF_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0LC_0LF1RF_1RE1RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6946_17 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0LB_1RF1LE_1RG0LC_0RE0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD0RB_1LF1RE_1LG0RC_0LE0LD_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_18 : ~halts (TM_from_str "1RB0RB_0LB0RC_1LD0RF_0LE0RD_1RF0LC_1RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB0LC_1RD0LF_0RE0LD_1LF0RC_1LG---_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_19 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0LD_1RE1LC_1RG1RF_1RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1LC_1RD0RD_1LE1RC_1LG1LF_1LB0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6946_20 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0RB0LC_1RF0RD_1LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LE0RD_0LB0RC_1LF0LD_1RG---_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_21 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD0RA_0LE1LE_1RC0LF_0LG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD0LA_0RE1RE_1LC0RF_0RG0RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_22 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RF_1LC1LA_1RC1RE_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LF_1RC1RA_1LC1LE_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_23 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_0LG1LE_1LC1LF_0RA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0RF_0RG1RE_1RC1RF_0LA1RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6946_24 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD0RG_0RE0LE_1LE1LA_0LA1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD0LG_0LE0RE_1RE1RA_0RA1LA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
