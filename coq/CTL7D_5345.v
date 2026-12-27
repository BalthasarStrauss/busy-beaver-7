(* CTL7D_5345.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5345) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LG1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RG1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_01 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1RG1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1LG1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0LG_0LE0RC_0LA1RF_1LB---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0RG_0RE0LC_0RA1LF_1RB---_0LB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_03 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0LG_0RE0RC_0LF1LF_1LB---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0RG_0LE0LC_0RF1RF_1RB---_0LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5345_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1RE_1RA0LC_1LD0RA_0LB---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD1LE_1LA0RC_1RD0LA_0RB---_0LE1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_05 : ~halts (TM_from_str "1RB1LG_0LC0LD_1RF1LA_---1RE_0RC0LB_1RA1RD_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_1LF1RA_---1LE_0LC0RB_1LA1LD_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE0RF_1LA1LG_1RE1RD_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE0LF_1RA1RG_1LE1LD_0RB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_07 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD1RC_1RE1RB_0LE0RF_1LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1LD1LC_1LE1LB_0RE0LF_1RG---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LB_0RE0LC_---1RF_1RA0RD_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RB_0LE0RC_---1LF_1LA0LD_0RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD0LD_1LE1RC_0LB1RF_0RD1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1LD0RD_1RE1LC_0RB1LF_0LD1RA_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_10 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1RD_1LE1RC_0LB1RF_0RD1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1LD1LD_1RE1LC_0RB1LF_0LD1RA_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_---1RD_1LE0LE_0RF1LD_0RC1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---1LD_1RE0RE_0LF1RD_0LC1LG_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_12 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RD_1LE0RF_0LA0LD_0RC0LA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LD_1RE0LF_0RA0RD_0LC0RA_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_13 : ~halts (TM_from_str "1RB1RA_0LB1LC_0LD0RG_1LE1RB_1LF0LE_0RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB1RC_0RD0LG_1RE1LB_1RF0RE_0LA0RC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_14 : ~halts (TM_from_str "1RB1RA_0LC1LD_1LE1LD_0LC0RG_1LF0LE_0RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RD_1RE1RD_0RC0LG_1RF0RE_0LA0RD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_15 : ~halts (TM_from_str "1RB1RA_0LC1LE_0LD1LC_1LA0LF_0RG0RA_1RF1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_0RD1RC_1RA0RF_0LG0LA_1LF1LE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_16 : ~halts (TM_from_str "1RB1RA_0RC0LG_0LD1RD_1LE0LA_0LF0LB_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_0RD1LD_1RE0RA_0RF0RB_1LA---_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_17 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RE_1LE1LD_0RA1LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LE_1RE1RD_0LA1RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_18 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE1LD_0RA1LF_0LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RD_1RE1RD_0LA1RF_0RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_19 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD1LG_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0RE0LA_1LF0RA_0LG0LB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0LE0RA_1RF0LA_0RG0RB_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_21 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RE0RD_1LF1RC_0LD1RG_0RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LE0LD_1RF1LC_0RD1LG_0LA0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1RA0LB_1RA1RD_0LG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RF0RD_1LA0RB_1LA1LD_0RG1RC_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5345_23 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD1LC_1RE0LF_---0RA_1RF1RG_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD1RC_1LE0RF_---0LA_1LF1LG_0RC1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5345_24 : ~halts (TM_from_str "1RB1RA_1LC1RE_---1LD_1LA0LF_0RA0LB_0LG0LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_---1RD_1RA0RF_0LA0RB_0RG0RA_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
