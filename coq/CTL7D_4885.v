(* CTL7D_4885.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4885) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LE0RG_1LF0RE_0LF0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RE0LG_1RF0LE_0RF0RA_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_01 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD0LB_1RA0LC_1RG0RF_1RE---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RD0RB_1LA0RC_1LG0LF_1LE---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_02 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LA0LB_1LF0RE_1RA---_1LG0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RA0RB_1RF0LE_1LA---_1RG0RF_1LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1RE0LF_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1LE0RF_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_04 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1RE0LC_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1LE0RC_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_05 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LF_1RA---_1LG0RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1LC0RF_1LA---_1RG0LE_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LC_1LE0LB_1RA0LF_---0LG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD1RC_1RE0RB_1LA0RF_---0RG_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_07 : ~halts (TM_from_str "1RB1RE_1LC1LD_1LA1LB_1LF0RE_1RC1RD_---0LG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1RA1RB_1RF0LE_1LC1LD_---0RG_0RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RC1LD_1RE0LF_1RG0RD_0LD1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LC1RD_1LE0RF_1LG0LD_0RD1LB_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LE1LD_0LB0LC_0RA0RF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RE1RD_0RB0RC_0LA0LF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_11 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LE_0LB0LA_1LC0RF_0RG0LC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RE_0RB0RA_1RC0LF_0LG0RC_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_12 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD---_1RE1LD_1RA0LF_0RG1LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD---_1LE1RD_1LA0RF_0LG1RE_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_13 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0LG_0LE0LD_1LF0RC_1RA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0RG_0RE0RD_1RF0LC_1LA0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RB_1LE1RD_0RA0LF_0LD0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LB_1RE1LD_0LA0RF_0RD0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4885_15 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD---_0RG0LA_1LF0RE_0LF1LA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LD_1RD---_0LG0RA_1RF0LE_0RF1RA_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_16 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RD_1LE0LE_0RF0LC_1RA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LD_1RE0RE_0LF0RC_1LA0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_17 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE0RD_1RC---_0RF0LB_1RA1RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE0LD_1LC---_0LF0RB_1LA1LE_1RB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_18 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RD0RC_1LE1RB_1LF0LE_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1LD0LC_1RE1LB_1RF0RE_1LA0RC_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_19 : ~halts (TM_from_str "1RB1RF_0LC1LB_---1LD_1LE0LA_1RD0LB_0RG1RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_---1RD_1RE0RA_1LD0RB_0LG1LA_0RE1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_20 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LC_0RE1RD_1LA1RA_---1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD1RC_0LE1LD_1RA1LA_---1LG_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_21 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LB0RD_1RE0LF_1RC0RA_1RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_1RB0LD_1LE0RF_1LC0LA_1LG0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_22 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LE1RD_0RB1RA_1LF1LE_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LB_0RE1LD_0LB1LA_1RF1RE_0LC1RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4885_23 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RD0RC_1LE1RB_1LF0LE_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LD0LC_1RE1LB_1RF0RE_1LA0LG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4885_24 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LD1RC_0RF1LE_1LC0LD_1LD0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1RD1LC_0LF1RE_1RC0RD_1RD0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
