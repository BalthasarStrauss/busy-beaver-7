(* CTL7D_4967.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4967) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_00 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA1RD_1LD0LB_0LF1LC_1RD0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_1LA1LD_1RD0RB_0RF1RC_1LD0RG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_01 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA1RD_1RA0LB_0LF1LD_1RA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_1LA1LD_1LA0RB_0RF1RD_1LA1RG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_02 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0RG_1LF1RD_0LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0LG_1RF1LD_0RA1LF_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_03 : ~halts (TM_from_str "1RB0RA_1LC1LG_---0LD_1LE0LD_1RF0RB_1RG1RE_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_---0RD_1RE0RD_1LF0LB_1LG1LE_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_04 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LD0LC_1RE0RB_1RG1RF_1RE---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RD0RC_1LE0LB_1LG1LF_1LE---_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LF0LD_1LA1LE_1RG1LF_1RE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RF0RD_1RA1RE_1LG1RF_1LE0RC_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LF_0RB1LG_0LD1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RF_0LB1RG_0RD1LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_07 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RE1LD_1LC0LC_1RG0RF_0RA1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_1LE1RD_1RC0RC_1LG0LF_0LA1LC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_08 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF1LD_0RE0LC_---1LB_1RE0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_1LF1RD_0LE0RC_---1RB_1LE0LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE0LA_0LA0RF_1LA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LE0RA_0RA0LF_1RA0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE0LG_1RA0LA_1LC0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE0RG_1LA0RA_1RC0LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RA1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1RE0RF_1LF1RD_---1LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1LE0LF_1RF1LD_---1RG_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_13 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_0RE0LD_1LF1RG_0LC1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_0LE0RD_1RF1LG_0RC1RC_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_14 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_0RE0LD_1LF1RG_0LC1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_0LE0RD_1RF1LG_0RC1LC_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_15 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_0RE0LD_1LF1RG_0LC1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_0LE0RD_1RF1LG_0RC1LF_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4967_16 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0LA_0RE0LD_1LF1RG_0LC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0RA_0LE0RD_1RF1LG_0RC0RA_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_17 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LC_0RF0LE_1LG1LD_1LB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_1LA1RC_0LF0RE_1RG1RD_1RB1RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_18 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD0LE_0LE0LG_1RA0LF_0LD0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RA_1RD0RE_0RE0RG_1LA0RF_0RD0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_19 : ~halts (TM_from_str "1RB0RB_1LB1LC_1RD1LG_0RF1RE_---1RF_1LC1RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_1LD1RG_0LF1LE_---1LF_1RC1LA_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_20 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE0LF_0LC0RC_1LB1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE0RF_0RC0LC_1RB1RG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RB0LD_1LE0LG_0LF0RC_0RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LB0RD_1RE0RG_0RF0LC_0LG0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4967_22 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RF0LD_1RA0LF_1RD0LG_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0LF0RD_1LA0RF_1LD0RG_0RA0RG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4967_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RF0LD_1RA0LF_1RD1RA_0LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0LF0RD_1LA0RF_1LD1LA_0RA1RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4967_24 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LG0LD_0LE0LF_1RA1RC_1LE1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RG0RD_0RE0RF_1LA1LC_1RE1RB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
