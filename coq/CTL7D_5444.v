(* CTL7D_5444.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5444) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1LD_1LE0LB_0RA0LA_1LA---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RF1RD_1RE0RB_0LA0RA_1RA---_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_01 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LB_---1RF_1RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RB_---1LF_1LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_02 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_03 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_04 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD1RF_0RB0LA_0LB---_1RB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD1LF_0LB0RA_0RB---_1LB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_05 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1RB_1RE1LC_---0RF_1RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1LB_1LE1RC_---0LF_1LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5444_06 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD0RA_1RD1LC_1LF---_1RD0LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD0LA_1LD1RC_1RF---_1LD0RG_0RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5444_07 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD0RA_1RF1LC_1LF---_1RD0LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD0LA_1LF1RC_1RF---_1LD0RG_0RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_08 : ~halts (TM_from_str "1RB1RF_0LB0RC_0LD---_1LE1RD_0LF0LD_1RG0RA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_0RD---_1RE1LD_0RF0RD_1LG0LA_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_09 : ~halts (TM_from_str "1RB1RF_0RC0LD_0LD1RA_1LE0RA_1LB0LB_0RG---_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_0RD1LA_1RE0LA_1RB0RB_0LG---_0LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_10 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1LF_0LE1RB_1RC1LD_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1RF_0RE1LB_1LC1RD_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_11 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LA_0RE0LC_1LB1RG_---1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RA_0LE0RC_1RB1LG_---1RD_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_12 : ~halts (TM_from_str "1RB1RF_0RC1LC_1LD0RA_0LE0RB_1LB1RF_1LB0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1RD0LA_0RE0LB_1RB1LF_1RB0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RF0LD_1LE---_1LB1LE_0RA0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LF0RD_1RE---_1RB1RE_0LA0LG_1RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_14 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RF0LD_1LE0RG_1LB0RB_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LF0RD_1RE0LG_1RB0LB_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_15 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE1RD_0RG0RB_1RB1LC_1RA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE1LD_0LG0LB_1LB1RC_1LA0RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_16 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE1RD_1RB0RB_1RB1LC_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE1LD_1LB0LB_1LB1RC_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_17 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1LB0LG_---1RA_0LC0RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE1RD_1RB0RG_---1LA_0RC0LE_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_18 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RG_0RA1LE_0LC1LF_1LD0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LG_0LA1RE_0RC1RF_1RD0LG_1RE1LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5444_19 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RG_0LE0LB_1RE0LA_0RG---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LG_0RE0RB_1LE0RA_0LG---_0LA0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_20 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RE0LC_0LD1RB_1LB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LE0RC_0RD1LB_1RB1LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5444_21 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD---_1RE1LD_1LF0LB_0RA1LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD---_1LE1RD_1RF0RB_0LA1RG_1LF0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_22 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RG0RD_1LE1LG_0LF---_1LB0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LG0LD_1RE1RG_0RF---_1RB0LA_1LF1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5444_23 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RC1LB_1RA1RE_1LF---_1RC0LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LC1RB_1LA1LE_1RF---_1LC0RG_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5444_24 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LA0LD_1RA1LE_0LF1LC_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_0RA0RD_1LA1RE_0RF1RC_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
