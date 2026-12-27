(* CTL7D_5103.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5103) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE1LD_1LB0RA_1LB1RF_0RD1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE1RD_1RB0LA_1RB1LF_0LD1LA_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_01 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LE0RD_1RA1LE_0LF0LE_1RD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1RE0LD_1LA1RE_0RF0RE_1LD0RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LE0RD_1RA1LE_0LF0LE_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1RE0LD_1LA1RE_0RF0RE_1LG0RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_03 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RA---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LA---_1LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_04 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RA0LD_0RD0LE_1LF0RG_0LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LA0RD_0LD0RE_1RF0LG_0RB0RF_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_05 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0LD_1LC0LC_1RF0RC_1LD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0RD_1RC0RC_1LF0LC_1RD1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_06 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1LD_1LF0LB_1RG0LA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1RD_1RF0RB_1LG0RA_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1LD_1LF0LB_1RG0RD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1RD_1RF0RB_1LG0LD_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1RE_1LF0LB_1RG0RC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1LE_1RF0RB_1LG0LC_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5103_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1RC---_1RB1LF_1LE1LB_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_1LC---_1LB1RF_1RE1RB_0RB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE1RD_1LE0RB_1RC0LF_0LD1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE1LD_1RE0LB_1LC0RF_0RD1LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1LE---_1LF0LB_1RF1RB_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1RE---_1RF0RB_1LF1LB_0RB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_13 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LD0LB_1RE0LC_1RF0RD_---1RA_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RD0RB_1LE0RC_1LF0LD_---1LA_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_14 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD0LC_1RE1RG_1LF1RD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD0RC_1LE1LG_1RF1LD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_15 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE0RB_1LC0LF_1LF0LE_1RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE0LB_1RC0RF_1RF0RE_1LA1RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5103_16 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE0RB_1LC0LG_1LF0LE_1RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE0LB_1RC0RG_1RF0RE_1LA1RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_17 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG0LD_1RE0LC_1RF0LC_0LA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LG0RD_1LE0RC_1LF0RC_0RA1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_18 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG0LD_1RE0LC_1RF0LC_0RA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LG0RD_1LE0RC_1LF0RC_0LA1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LC_0RE1LD_1LA0LB_1RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RC_0LE1RD_1RA0RB_1LA0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LC_1RE1LD_1RB0LC_1RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RC_1LE1RD_1LB0RC_1LA0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_21 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0LC_0RE0LB_1RF0LB_0RA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_0RD0RC_0LE0RB_1LF0RB_0LA0RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_22 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0LC_0RE0LB_1RF1LG_0RA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_0RD0RC_0LE0RB_1LF1RG_0LA1LD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_23 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0LC_0RE0LB_1RF1RC_0RA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_0RD0RC_0LE0RB_1LF1LC_0LA1LD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5103_24 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LA0LB_1LB1RE_1RF0RD_---1RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1RA0RB_1RB1LE_1LF0LD_---1LA_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
