(* CTL7D_4817.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4817) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_00 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1LD_1LA1LD_0RD0LF_1LG---_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1RD_1RA1RD_0LD0RF_1RG---_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_01 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD0RB_1LE1LF_1RA0LD_0LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_1RD0LB_1RE1RF_1LA0RD_0RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LF_1RA0LC_1RF0RG_1LC1RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RF_1LA0RC_1LF0LG_1RC1LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_03 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LE_1LE---_1RA1LF_0RG0LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RE_1RE---_1LA1RF_0LG0RG_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LC0RD_---1LE_0LF0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RC0LD_---1RE_0RF0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_05 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_0LC0RG_1LF1RE_0LA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_0RC0LG_1RF1LE_0RA0RF_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_06 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1LC_1LE0LF_1RA0LD_1LG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1RC_1RE0RF_1LA0RD_1RG0RB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_07 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1LC_1LE1LF_1RA0LD_1LG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1RC_1RE1RF_1LA0RD_1RG0LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_08 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1RC_1LE0LA_1RB1LF_0LC1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_0RD1LC_1RE0RA_1LB1RF_0RC1RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4817_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0LD_1RE0RF_1LF0RD_0RG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0RD_1LE0LF_1RF0LD_0LG0RB_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4817_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0LD_1RE0RF_1LF0RD_1RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0RD_1LE0LF_1RF0LD_1LG0RB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4817_11 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE0LD_1LB0RG_0LF1RF_0RD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE0RD_1RB0LG_0RF1LF_0LD1LG_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_12 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1RC_1RE1LB_1RA0RF_0RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD1LC_1LE1RB_1LA0LF_0LD0LG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_13 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA0LD_1LB1LD_---0RF_0RG1RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA0RD_1RB1RD_---0LF_0LG1LA_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_14 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB0RC_0LG1RF_---0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB0LC_0RG1LF_---0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_15 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB0RC_0LG1RF_---0LD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB0LC_0RG1LF_---0RD_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4817_16 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD0LC_1RE0LA_0LF1RF_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD0RC_1LE0RA_0RF1LF_1LE0LG_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_17 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA1LD_1LC0LF_1RC1RA_---1LG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA1RD_1RC0RF_1LC1LA_---1RG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_18 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RD0LB_1RA0RC_1RF1LB_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LD0RB_1LA0LC_1LF1RB_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_19 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LB_1RA0LG_1LG1RF_0RE0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RB_1LA0RG_1RG1LF_0LE0LA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4817_20 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD0LC_1RE0LA_1RF1RB_1RG---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD0RC_1LE0RA_1LF1LB_1LG---_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4817_21 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_1RE---_1RB1LF_1LE0LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_1LE---_1LB1RF_1RE0RG_0LB1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4817_22 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LB_1RE1LG_0RF---_1RA0LC_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RB_1LE1RG_0LF---_1LA0RC_0RC1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4817_23 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0LE0LG_1RF0LC_0RA1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0RE0RG_1LF0RC_0LA1LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4817_24 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0LE1LG_1RF0LC_0RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0RE1RG_1LF0RC_0LA1LD_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
