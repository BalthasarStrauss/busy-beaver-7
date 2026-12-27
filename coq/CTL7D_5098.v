(* CTL7D_5098.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5098) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_00 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LE0LC_0RA1LD_---0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RE0RC_0LA1RD_---0LG_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5098_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_0RE1LE_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_0LE1RE_0LF---_1RG0LF_0RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_02 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE0RG_0LE0LA_1LE0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE0LG_0RE0RA_1RE0LF_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5098_03 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE1LC_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE1RC_1RF---_1RG0LF_0RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_04 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD0RA_0LD1LA_1RA0LG_---1LE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_0LD0LA_0RD1RA_1LA0RG_---1RE_0RE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_05 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD0LE_0LE1LD_0LF0LC_1RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD0RE_0RE1RD_0RF0RC_1LG0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_06 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD0RB_0LD1RE_1LF---_1LG0LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD0LB_0RD1LE_1RF---_1RG0RE_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_07 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RC_1LE---_1LA0LA_1LF0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD0LC_1RE---_1RA0RA_1RF0RG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_08 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD0RA_1LE1RG_1RA0LC_1RE1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_0RD0LA_1RE1LG_1LA0RC_1LE1LD_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_09 : ~halts (TM_from_str "1RB1RF_1LC0LA_0RA0LD_1LE0LD_1LC0RD_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0LA0RD_1RE0RD_1RC0LD_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_10 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1RE0RG_1LB0LA_0RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1LE0LG_1RB0RA_0LG---_1LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_11 : ~halts (TM_from_str "1RB1RF_1LC0LC_---0RD_1RA1LE_1LD1LG_1RC1RB_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_---0LD_1LA1RE_1RD1RG_1LC1LB_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LA0LB_1LG0RE_1RA1RC_1RA---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RA0RB_1RG0LE_1LA1LC_1LA---_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_13 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LA1LD_1LA1LB_---1LF_1RG0LD_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RA1RD_1RA1RB_---1RF_1LG0RD_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_14 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1LB0RD_0RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1RB0LD_0LG---_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_15 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LE0LD_0RB0LB_1RA0RD_1RG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RE0RD_0LB0RB_1LA0LD_1LG0LE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_16 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LE0LD_1LC1LC_1RA0LC_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RE0RD_1RC1RC_1LA0RC_1LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_17 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0LD_0LE1RE_0LB0LE_1RA---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA0RD_0RE1LE_0RB0RE_1LA---_1RE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_18 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0LD_0RE0LG_0LB0LE_1RA---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA0RD_0LE0RG_0RB0RE_1LA---_1RE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_19 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0RD_0LD1LE_0LB0LE_1RA---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA0LD_0RD1RE_0RB0RE_1LA---_1LD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_20 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0RD_1RA1LE_0LB0LE_1RA---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA0LD_1LA1RE_0RB0RE_1LA---_1RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_21 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA1LD_0RE0LC_---1LC_0RD1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA1RD_0LE0RC_---1RC_0LD1LA_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5098_22 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RD0LB_0LE0LD_1RF0LG_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LD0RB_0RE0RD_1LF0RG_1LA---_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_23 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0RD_0RD1LB_1RA1LF_0LD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE0LD_0LD1RB_1LA1RF_0RD0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5098_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_0LE0LG_1RE1LB_0RA---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_0RE0RG_1LE1RB_0LA---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
