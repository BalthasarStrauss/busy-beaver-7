(* CTL7D_138.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 138) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RB_1RE1LA_0LD1LG_1RC0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LB_1LE1RA_0RD1RG_1LC0LC_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_01 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RC_0LF1LG_1LA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LC_0RF1RG_1RA0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_02 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RC_0RE1LF_0LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LC_0LE1RF_0RG---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA1RC_0LF1LG_1LA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA1LC_0RF1RG_1RA0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_138_04 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RG_0LB0RF_1LD0RA_1RA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LG_0RB0LF_1RD0LA_1LA0RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LD_0RA---_1RE1RF_1LA0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RD_0LA---_1LE1LF_1RA0RG_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_0LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC1RF_0LB0RF_1RG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC1LF_0RB0LF_1LG0RC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC1RF_0LB0RF_1RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC1LF_0RB0LF_1LG0RC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_138_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RE_0LA0RG_1LD1RF_0RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LE_0RA0LG_1RD1LF_0LA0RA_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD---_1LA1LE_1LF0LC_0RB0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD---_1RA1RE_1RF0RC_0LB0LG_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_1LC---_1LA0LA_0RG0RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LA_1RC---_1RA0RA_0LG0LE_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_138_12 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LF_1RE1RG_1RB0RC_0RE1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RF_1LE1LG_1LB0LC_0LE1RA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_13 : ~halts (TM_from_str "1RB1LE_1LC---_0RA1LD_0LE0LG_0RF0RB_1RF1RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LA1RD_0RE0RG_0LF0LB_1LF1LC_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_14 : ~halts (TM_from_str "1RB1LE_1LC---_0RA1LD_0LE0LG_0RF1LD_1RF1RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LA1RD_0RE0RG_0LF1RD_1LF1LC_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_15 : ~halts (TM_from_str "1RB1LE_1LC---_0RA1LD_0LE0LG_0RF1LD_1RF1RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LA1RD_0RE0RG_0LF1RD_1LF1LC_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_16 : ~halts (TM_from_str "1RB1LE_1LC---_1RE1LD_0RE0LD_0LA1RF_1RG0RC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LE1RD_0LE0RD_0RA1LF_1LG0LC_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_138_17 : ~halts (TM_from_str "1RB1LE_1LC0LA_1RA0LD_0LC0LB_1LG0RF_0RC1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_1LA0RD_0RC0RB_1RG0LF_0LC1LF_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_18 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LD1LB_0RE1RA_1RF0RG_1RA0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_0RD1RB_0LE1LA_1LF0LG_1LA0LD_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_19 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LD0LD_1LA0LG_---0RF_1RA1RF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_0RD0RD_1RA0RG_---0LF_1LA1LF_1RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_20 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LD1LC_0RE0RA_1RF0LG_0RA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_0RD1RC_0LE0LA_1LF0RG_0LA0LE_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_21 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RF0RD_1RC0LE_1LB---_0RE0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LF0LD_1LC0RE_1RB---_0LE0LG_0LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_22 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LF0LD_0LE---_1RF0LA_1LA0RB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_0RF0RD_0RE---_1LF0RA_1RA0LB_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_23 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RE1RD_0RE0LA_1RF1LA_0RB0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LE1LD_0LE0RA_1LF1RA_0LB0LC_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_138_24 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_0LB0RE_1RF0RG_0RA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_0RB0LE_1LF0LG_0LA0LD_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
