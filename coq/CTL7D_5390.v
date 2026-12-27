(* CTL7D_5390.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5390) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5390_00 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD1LB_0RE0LA_0RA0RF_0LE0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD1RB_0LE0RA_0LA0LF_0RE0RD_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RE1RA_1RF0RA_1RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LE1LA_1LF0LA_1LG0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_1RF0RB_1RB1LC_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_1LF0LB_1LB1RC_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RE0LD_1LA1LC_---0RF_1RG1RD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LE0RD_1RA1RC_---0LF_1LG1LD_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5390_04 : ~halts (TM_from_str "1RB0LC_1RC0LG_0LD0RB_0LF1RE_1LA---_1RA1LE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_0RD0LB_0RF1LE_1RA---_1LA1RE_0LA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_05 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RG_1LE0LA_0LF1LD_0RA---_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LG_1RE0RA_0RF1RD_0LA---_0RF1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_06 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1LE0LA_0LF1LD_0RA---_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1RE0RA_0RF1RD_0LA---_0RF1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_07 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1LE0LA_0LF1LD_0RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1RE0RA_0RF1RD_0LG---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1RD_1LE1RG_1LF1LA_1LG0LA_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---1LD_1RE1LG_1RF1RA_1RG0RA_0LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_09 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA1LD_1LE---_1LC0RC_0RE1RG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RA1RD_1RE---_1RC0LC_0LE1LG_0LE0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5390_10 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LE1RD_1LC0RB_---1LF_1LG1RB_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RE1LD_1RC0LB_---1RF_1RG1LB_1RA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5390_11 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0LA_0LE1RF_1RD1LE_1RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0RA_0RE1LF_1LD1RE_1LG0LA_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5390_12 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0LA_0LE1LC_1RF1LE_---1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0RA_0RE1RC_1LF1RE_---1LG_0LD0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LE_1LE1LB_0RC1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RE_1RE1RB_0LC1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5390_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1RD1LA_1RF0LE_1RB---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1LD1RA_1LF0RE_1LB---_0LE1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_15 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD1RF_1LE1LE_1LA1LE_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD1LF_1RE1RE_1RA1RE_---0LG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_16 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD1RF_1LE1LE_1LA1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD1LF_1RE1RE_1RA1RE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_17 : ~halts (TM_from_str "1RB0LD_1LB1LC_0LD1RG_1RE1RF_0RA---_1LF0LC_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_0RD1LG_1LE1LF_0LA---_1RF0RC_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_18 : ~halts (TM_from_str "1RB0LD_1LC0LD_---1LA_1LB1LE_1RF1LD_0LE0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_---1RA_1RB1RE_1LF1RD_0RE0LG_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5390_19 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LB_0RA0LE_1RC1LG_0LD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RB_0LA0RE_1LC1RG_0RD1LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_20 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_0LC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_0RC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_21 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5390_22 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5390_23 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LB_1RD0LB_0RF1LD_0RG1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0LA1RB_1LD0RB_0LF1RD_0LG1LC_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5390_24 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD---_1RE1RD_1LB0RD_0LA1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD---_1LE1LD_1RB0LD_0RA1RG_0RA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
