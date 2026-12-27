(* CTL7D_5361.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5361) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5361_00 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD0LF_1LE0RG_0RF1LB_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD0RF_1RE0LG_0LF1RB_0RA0RC_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5361_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RC0LD_1RA1LF_1LC0LG_---1RA_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LC0RD_1LA1RF_1RC0RG_---1LA_0LG0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5361_02 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LE0LD_1RD1LC_1RF0LE_1RA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_0RE0RD_1LD1RC_1LF0RE_1LA---_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5361_03 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RA0LD_1RD1LC_1RF0LE_1RA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LA0RD_1LD1RC_1LF0RE_1LA---_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_04 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_1RG1RE_0LF1LA_0RF0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_1LG1LE_0RF1RA_0LF0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5361_05 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RB_1RG1LA_1LF1RD_0RC0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD1LB_1LG1RA_1RF1LD_0LC0LB_---0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_06 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LG_---1LA_1RE1LF_0RA0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RG_---1RA_1LE1RF_0LA0RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5361_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD0RB_---1LA_1LF0LA_0LA0LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD0LB_---1RA_1RF0RA_0RA0RC_1RE0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RA_1RF1LC_0LC0RG_1LB0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LA_1LF1RC_0RC0LG_1RB0RF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_09 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RF_1RB1LD_1LG0LA_0LD0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LF_1LB1RD_1RG0RA_0RD0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_10 : ~halts (TM_from_str "1RB1LF_0LC1RD_0RG0LD_1RE0LF_1RB---_1LA1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_0LG0RD_1LE0RF_1LB---_1RA1LC_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_11 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD1RE_1LB0LF_1RE0RA_0LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD1LE_1RB0RF_1LE0LA_0RG1RD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1LA_1LD1RE_0LA1RC_---1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1RA_1RD1LE_0RA1LC_---1RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RD_1LE1RF_---1LF_1LG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0LD_1RE1LF_---1RF_1RG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_14 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD1RF_0RE0RG_1LA---_1LB0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD1LF_0LE0LG_1RA---_1RB0RG_0LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_15 : ~halts (TM_from_str "1RB1LF_1LC0LC_---1RD_1RB0RE_0RF1RC_1LG1LF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_---1LD_1LB0LE_0LF1LC_1RG1RF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_16 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA1RE_1RF1RC_1LF1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA1LE_1LF1LC_1RF1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_17 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA1RE_1RF1RC_1LG1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA1LE_1LF1LC_1RG1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_18 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA1RE_1RF1RC_1RG1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA1LE_1LF1LC_1LG1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_19 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LD0LD_1LE0LF_1RA0LF_1LB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RD0RD_1RE0RF_1LA0RF_1RB1LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_20 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LD0LD_1LE0LF_1RF0LF_1LB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RD0RD_1RE0RF_1LF0RF_1RB1LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_21 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LF1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RF1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_22 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LF1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RF1LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_23 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LG0RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RG0LA_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5361_24 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1RG1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1LG1LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
