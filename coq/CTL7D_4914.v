(* CTL7D_4914.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4914) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_00 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1RA_1LE0LD_1RA1LF_0LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1LA_1RE0RD_1LA1RF_0RG0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1LA_1LF1LE_1LD1RA_1LA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_0RD1RA_1RF1RE_1RD1LA_1RA1RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1LA_1LF1LE_1LD1RA_1RF1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_0RD1RA_1RF1RE_1RD1LA_1LF1RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_03 : ~halts (TM_from_str "1RB0RC_0LA0LC_1LD0RF_0LE0LD_1RF0LC_1RG---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RC_1RD0LF_0RE0RD_1LF0RC_1LG---_1LB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_04 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE1RB_1LF0LE_1RB0LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE1LB_1RF0RE_1LB0RG_1LD0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_05 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE1RB_1LF0LE_1RB0LG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE1LB_1RF0RE_1LB0RG_1LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_06 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE1RB_1LF0LE_1RB0LG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE1LB_1RF0RE_1LB0RG_1LD1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_07 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD0RB_1LE0LB_1LF0LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD0LB_1RE0RB_1RF0RE_0RG0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_08 : ~halts (TM_from_str "1RB0RC_0LC0LD_0LE0RD_1LC1RG_1LF0LE_1RD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RD_0RE0LD_1RC1LG_1RF0RE_1LD0LB_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_09 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LE0LD_1LC0RG_1LA1RA_---0RD_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1RE0RD_1RC0LG_1RA1LA_---0LD_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4914_10 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LC0LE_1LD0RA_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE0RD_1RC0RE_1RD0LA_1LA0LG_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_11 : ~halts (TM_from_str "1RB0RC_0LC1RB_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_12 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA0LD_1LC0RE_1LB---_0RG1RC_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA0RD_1RC0LE_1RB---_0LG1LC_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_13 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA0LD_1LC0RE_1LB---_0RG1RC_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA0RD_1RC0LE_1RB---_0LG1LC_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_14 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD0RF_1LE0LC_0LA0LD_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD0LF_1RE0RC_0RA0RD_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_15 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RF_0LE0LF_0RE0LF_1LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_1RD0LF_0RE0RF_0LE0RF_1RA0LG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_16 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LD0RG_0LE---_1RF0LB_0RA1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LD_1RD0LG_0RE---_1LF0RB_0LA1LG_0RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_17 : ~halts (TM_from_str "1RB0RC_1LA---_1LE1RD_0RC1RA_0LF0LE_1RG0LC_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE1LD_0LC1LA_0RF0RE_1LG0RC_1LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_18 : ~halts (TM_from_str "1RB0RC_1LA---_1LF1LD_0RD1RE_1LE1RA_0LG0LF_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RF1RD_0LD1LE_1RE1LA_0RG0RF_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_19 : ~halts (TM_from_str "1RB0RC_1LC---_0LD1RD_1RF0LE_1LG1LD_1RA0RB_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0RD1LD_1LF0RE_1RG1RD_1LA0LB_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4914_20 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD1LB_0RE1RD_1LF1RD_0LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD1RB_0LE1LD_1RF1LD_0RG0RB_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4914_21 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1RB_0LC1LG_0RE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1LB_0RC1RG_0LE0RG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD0RD_0LE1LE_1RA1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD0LD_0RE1RE_1LA1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_23 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD0LB_0RF1LE_1LD1RA_1RE1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LD0RB_0LF1RE_1RD1LA_1LE1LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4914_24 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF1RD_1LB1RD_1LB0LB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF1LD_1RB1LD_1RB0RB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
