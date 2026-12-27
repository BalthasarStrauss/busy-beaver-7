(* CTL7D_5362.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5362) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5362_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LA0LF_1LA0RB_1RF0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_1RA0RF_1RA0LB_1LF0RG_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5362_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0LG_0LE0RC_0RF1RF_1LB---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0RG_0RE0LC_0LF1LF_1RB---_0LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RG_1RE1RB_1LA1LF_1RB0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LG_1LE1LB_1RA1RF_1LB0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LC_1RE---_0RF1RB_1RG0RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RC_1LE---_0LF1LB_1LG0LA_1RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_04 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD1LA_1LD1LE_0RB1LF_0LA1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD1RA_1RD1RE_0LB1RF_0RA1LC_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5362_05 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD1LC_1LE0RA_1RF1RE_0LD0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD1RC_1RE0LA_1LF1LE_0RD0LE_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_06 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0RD_1LA1RE_1RF1RC_1LA1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0LD_1RA1LE_1LF1LC_1RA1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LD0LB_0RE0LE_1LD1LF_0RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0RD0RB_0LE0RE_1RD1RF_0LG---_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LF1RE_1RF0RC_1LA1LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RF1LE_1LF0LC_1RA1RA_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_09 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_0LF0LE_1LB1LE_0LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_0RF0RE_1RB1RE_0RB1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_10 : ~halts (TM_from_str "1RB1LG_1RC1RE_0LD0RE_---0RE_1RF0LF_0LA1RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_0RD0LE_---0LE_1LF0RF_0RA1LG_1LB1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_11 : ~halts (TM_from_str "1RB1RA_0LC---_1LC1LD_1RE0LD_0RG1RF_1RA0RE_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_1RC1RD_1LE0RD_0LG1LF_1LA0LE_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5362_12 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LA0RD_1RE1LG_1LF0LD_0LC1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RA0LD_1LE1RG_1RF0RD_0RC1RF_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5362_13 : ~halts (TM_from_str "1RB1RA_0LC1LE_1LD0RB_0RA1LC_0RF0RG_---1RE_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_1RD0LB_0LA1RC_0LF0LG_---1LE_0LB0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_14 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD1LC_1LD1LE_1RB0LC_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RD1RC_1RD1RE_1LB0RC_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_15 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LE_1LE0RG_0LF1LD_1RA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RE_1RE0LG_0RF1RD_1LA1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_16 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1RD_1LE0RG_0LF1LD_1RA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD1LD_1RE0LG_0RF1RD_1LA1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_17 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE1LD_0RA1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RD_1RE1RD_0LA1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_18 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RD_1LE1LD_0RA1LF_1LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LD_1RE1RD_0LA1RF_1RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_19 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_1LF1RE_1RD1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_1RF1LE_1LD1LG_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_20 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LD0LB_0RE1RD_0RA1RG_1LB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RD0RB_0LE1LD_0LA1LG_1RB1RD_0LC---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5362_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0RC0LA_1LF0LG_1RG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0LC0RA_1RF0RG_1LG0RC_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1RA0LB_1RA1RD_1LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RF0RD_1LA0RB_1LA1LD_1RG1RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LG0LD_1RA0LB_1LF1RD_0RA---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RG0RD_1LA0RB_1RF1LD_0LA---_1RF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5362_24 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE1LG_0LC1LE_0RA1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE1RG_0RC1RE_0LA1LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
