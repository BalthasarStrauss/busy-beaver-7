(* CTL7D_105.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 105) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_00 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA0RB_1LF0RE_1RD1RG_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA0LB_1RF0LE_1LD1LG_1RC0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_01 : ~halts (TM_from_str "1RB0RF_0RC0LE_0RD0LD_1LB---_1RA1LE_1LD1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_0LD0RD_1RB---_1LA1RE_1RD1LG_1LE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_02 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RE_1RE0LG_0LA1LE_0LC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LE_1LE0RG_0RA1RE_0RC---_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_03 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_04 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1LC_1RE0RA_1RF---_1LG1LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD1RC_1LE0LA_1LF---_1RG1RG_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_05 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1RG_1LE0RA_0LB1LA_1LE1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD1LG_1RE0LA_0RB1RA_1RE1LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_06 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD0RE_1LE1LA_0LA1LE_0LC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD0LE_1RE1RA_0RA1RE_0RC0LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_07 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0LE_1RE0LF_1LC1LB_1RA1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0RE_1LE0RF_1RC1RB_1LA1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_08 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0LE_1RE1LA_1LC1LB_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0RE_1LE1RA_1RC1RB_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_105_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LE1RC_1RA1LD_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD1RE_0RE1LC_1LA1RD_0LG0RA_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_105_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LE1RC_1RA1LD_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD1RE_0RE1LC_1LA1RD_1LG0RA_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_105_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LE1RC_1RA1LD_1RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD1RE_0RE1LC_1LA1RD_1LG0RA_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_105_12 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0LE0LF_1LA0LC_0LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RE_0RE0RF_1RA0RC_0RD1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_105_13 : ~halts (TM_from_str "1RB0RF_0RC0RD_1RD0LD_1LC0LE_0LF1RE_1LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1LD0RD_1RC0RE_0RF1LE_1RC0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_105_14 : ~halts (TM_from_str "1RB0RF_0RC0RF_0RD0LG_1LE1RA_0LF---_1LC0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LF_0LD0RG_1RE1LA_0RF---_1RC0LG_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_105_15 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD0LD_1LC0LE_0LF1RE_1LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LF_1LD0RD_1RC0RE_0RF1LE_1RC0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_16 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LE_0LE0LD_1LF0RC_1RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RE_0RE0RD_1RF0LC_1LA0RC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_17 : ~halts (TM_from_str "1RB0RF_0RC1LD_0RD1RG_1LE0LF_1LF---_1LG0RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_0LD1LG_1RE0RF_1RF---_1RG0LA_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_18 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RD_1LB0RA_0LB0LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LD_1RB0LA_0RB0RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_19 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_1RE1RB_1LC1LB_1LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1LD0RE_1LE1LB_1RC1RB_1RA0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_20 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0LE_1RE0LF_1LC1LB_1LA1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD0RE_1LE0RF_1RC1RB_1RA1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_21 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0LE_1RE0LF_1LC1LB_1LF1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD0RE_1LE0RF_1RC1RB_1RF1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_22 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0LB_1LE0RA_1RB0LC_0LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0RB_1RE0LA_1LB0RC_0RB1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_23 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0LB_1LE0RA_1RB0LC_1LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0RB_1RE0LA_1LB0RC_1RB1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_105_24 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE1LD_1RA0RB_0LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE1RD_1LA0LB_0RB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
