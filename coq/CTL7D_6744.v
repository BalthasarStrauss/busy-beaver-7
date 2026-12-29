(* CTL7D_6744.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6744) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_00 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LA_1RF0LB_0LD0RC_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0RA_1LF0RB_0RD0LC_1LA0LE_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_01 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0LC_1RF1RE_---1LC_1LF0RA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0RC_1LF1LE_---1RC_1RF0LA_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LD_1LE1RA_1RF1LF_0LB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0RD_1RE1LA_1LF1RF_0RB0LC_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_03 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RC_---0LE_1LF1LE_0RB0LF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LC_---0RE_1RF1RE_0LB0RF_0LC1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RF_1RF0LE_1LD0LC_1RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LF_1LF0RE_1RD0RC_1LC1LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_05 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_0RG0RC_1LF1LC_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_0LG0LC_1RF1RC_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LD_1RA1LE_0RC0RF_---0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RD_1LA1RE_0LC0LF_---0RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6744_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RB_1RF0LE_1LF1RA_0LA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LB_1LF0RE_1RF1LA_0RA0RC_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_08 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD1RE_1LB0LB_1LE0LB_0RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0LD1LE_1RB0RB_1RE0RB_0LA---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LD_1RA1LE_0RC0RF_0RC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RD_1LA1RE_0LC0LF_0LC0RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6744_10 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1LC_1RE0LC_0LB1RF_---1RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1RC_1LE0RC_0RB1LF_---1LA_0LB1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6744_11 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LC_1RE0LA_---1RF_1LD0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1RC_1LE0RA_---1LF_1RD0LG_0LB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_12 : ~halts (TM_from_str "1RB1LA_0LC1RF_0RD0RC_1LE1RD_1LA0LA_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_0LD0LC_1RE1LD_1RA0RA_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_13 : ~halts (TM_from_str "1RB1LA_0RC0LG_0LD1RC_0RE1RA_1LE1LF_1LB1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_0RD1LC_0LE1LA_1RE1RF_1RB1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_14 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LC1LD_1LE1LB_0RF---_0RB1RF_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RC1RD_1RE1RB_0LF---_0LB1LF_0RA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LG_0LD1LE_1LF0LE_1RG---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD0RG_0RD1RE_1RF0RE_1LG---_1LG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_16 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RC_1LE0LA_1RA1LF_1LG0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LC_1RE0RA_1LA1RF_1RG0RD_---0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_17 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RF_0LB0RC_1LB0LA_1RG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD1LF_0RB0LC_1RB0RA_1LG1LC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_18 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RE0LD_1RF1LE_1RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RC0RA_0LE0RD_1LF1RE_1LG0LA_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6744_19 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD0LA_1LD0RE_1RF1LF_0LC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1LD0RA_1RD0LE_1LF1RF_0RC1LG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_20 : ~halts (TM_from_str "1RB1LA_1LA1RC_---1RD_1RE0LG_0RF0RE_1LG1RF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---1LD_1LE0RG_0LF0LE_1RG1LF_0LG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_21 : ~halts (TM_from_str "1RB1LA_1LA1RC_---1RD_1RE0LG_0RF0RE_1LG1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---1LD_1LE0RG_0LF0LE_1RG1LF_1RA0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_22 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RD1RC_0RE0RC_0LF0LB_0LA---_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LD1LC_0LE0LC_0RF0RB_0RA---_1LD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6744_23 : ~halts (TM_from_str "1RB1LA_1LC1RD_---0RA_1LE0LC_1LF1LE_1RG0LD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_---0LA_1RE0RC_1RF1RE_1LG0RD_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6744_24 : ~halts (TM_from_str "1RB1LA_1RC0LB_0RD0RF_1RE0LA_1LD0RG_1LE1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_0LD0LF_1LE0RA_1RD0LG_1RE1LF_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
