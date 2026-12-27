(* CTL7D_5017.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5017) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LA0LE_0LD1LD_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LA_1RA0RE_0RD1RD_0LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LA0LE_0LD1LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LA_1RA0RE_0RD1RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RG_0RE0LA_1LF0RA_1LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LG_0LE0RA_1RF0LA_1RA0RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RA_1RA0LE_1RD1LF_0LC0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LA_1LA0RE_1LD1RF_0RC0LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1RC0LA_1RF1LD_0RA1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1LC0RA_1LF1RD_0LA1LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RB_1LE1LF_---0LA_1LB0RA_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0LB_1RE1RF_---0RA_1RB0LA_0LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_06 : ~halts (TM_from_str "1RB0LE_0LC0LB_1RF1LD_0RA0RE_1LB1RG_1RG---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_1LF1RD_0LA0LE_1RB1LG_1LG---_0LE1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_07 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1LD_1LE1LF_1LA0RF_0LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1RD_1RE1RF_1RA0LF_0RA1RG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_08 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LA1LD_0RE0LF_1LB0RE_0LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RA1RD_0LE0RF_1RB0LE_0RG0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1LD_1RF0LF_1RG1LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1RE1RD_1LF0RF_1LG1RA_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_10 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LG1LD_1RE1LC_---1RF_0LC0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1RG1RD_1LE1RC_---1LF_0RC0LB_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_11 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RB1RD_0LE---_1RF0RE_1LG1RB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1LB1LD_0RE---_1LF0LE_1RG1LB_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_12 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA0LF_1RD0LF_1RB1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA0RF_1LD0RF_1LB1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_13 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA1LE_1RF1LE_0RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA1RE_1LF1RE_0LA0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_14 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1LG_1LE0RF_1LF1LB_0LA1RD_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1RG_1RE0LF_1RF1RB_0RA1LD_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_15 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RF_1LE1RE_1RD0LA_0RG0RB_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LF_1RE1LE_1LD0RA_0LG0LB_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_16 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA0RC_1LG1LE_1RF0LB_1RC0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RA0LC_1RG1RE_1LF0RB_1LC0LE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_17 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RG_1RE1RF_1LF1RD_1LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LG_1LE1LF_1RF1LD_1RA0RF_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_18 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LE0RE_1LA0LF_1LE0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RA_1RE0LE_1RA0RF_1RE0RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_19 : ~halts (TM_from_str "1RB0LE_0RC0RE_0RD0LA_1LA0LF_1LD0RA_0LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0LD0RA_1RA0RF_1RD0LA_0RE1RG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5017_20 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RG_1LA0LF_1LD1LC_0LA0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0LG_1RA0RF_1RD1RC_0RA0LF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_---1LA_1LA0LA_1RB1RG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_---1RA_1RA0RA_1LB1LG_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5017_22 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_---1LA_1LA0LA_1RB1RG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_---1RA_1RA0RA_1LB1LG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_23 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RG_1LA1LF_1LF0LD_0LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD1LG_1RA1RF_1RF0RD_0RG0LE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5017_24 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RG_1LA1LF_1RC0LD_0LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD1LG_1RA1RF_1LC0RD_0RG0LE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
