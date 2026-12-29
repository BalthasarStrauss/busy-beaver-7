(* CTL7D_6759.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6759) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6759_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_0LD0RD_1LE0RF_1LE1LA_---1RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0RD0LD_1RE0LF_1RE1RA_---1LA_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_1RE0LE_0RA1LF_0LE1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_1LE0RE_0LA1RF_0RE1RF_0LA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6759_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD0LG_1RE1RB_1LF0LE_1RA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0LD0RG_1LE1LB_1RF0RE_1LA1RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_03 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0LD_0LD1LE_1LF0LE_1RG---_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0RD_0RD1RE_1RF0RE_1LG---_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_04 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0RE_0RD1RA_0LE1LF_1LC0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0LE_0LD1LA_0RE1RF_1RC0RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6759_05 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0RG_1RE0RC_1LF0RD_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0LG_1LE0LC_1RF0LD_0RA0RE_0LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_06 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RF1LA_1RA0RE_0LB---_0RA0RF_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LF1RA_1LA0LE_0RB---_0LA0LF_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6759_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LD_0LE1RF_1RA1LE_0LB---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RD_0RE1LF_1LA1RE_0RB---_1LA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6759_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_1LB---_0LF1LC_1RA1LD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_1RB---_0RF1RC_1LA1RD_1RG0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_0RE0LB_1LF1LE_1RA0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_0LE0RB_1RF1RE_1LA0RE_1LA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6759_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LB_1RE1RD_1LB0RF_0RE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RB_1LE1LD_1RB0LF_0LE0LA_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_1LC1RE_0RF1RG_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_1RC1LE_0LF1LG_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6759_12 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RA0LD_1LE0RF_0LC0LB_1RC---_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LA0RD_1RE0LF_0RC0RB_1LC---_0RC1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6759_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LC_1RA0LC_---1RF_0LC0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RC_1LA0RC_---1LF_0RC0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6759_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LC_1RA0LC_---1RF_1RD0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RC_1LA0RC_---1LF_1LD0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_15 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE0LC_0LC0LD_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE0RC_0RC0RD_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA1LD_0RE1LC_---0LB_1RA0RD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RA1RD_0LE1RC_---0RB_1LA0LD_1LE0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_17 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1LG_1LC0RE_---0RF_0RC0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD1RG_1RC0LE_---0LF_0LC0RC_1LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_18 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RA_1RE0RF_1LB0LB_1LB1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1LA_1LE0LF_1RB0RB_1RB1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_19 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0LE_1RE0LC_1LD1LF_0RB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0RE_1LE0RC_1RD1RF_0LB0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_20 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LC_0RB0LE_0LC0RF_1RA---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RC_0LB0RE_0RC0LF_1LA---_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6759_21 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_0LE1LD_1RA0LF_1RE1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LC_0RE1RD_1LA0RF_1LE1RA_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_22 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LC0LD_1RA1RE_0RF0LA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RC0RD_1LA1LE_0LF0RA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_23 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RF_1RG1LB_1LB1LD_---0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LF_1LG1RB_1RB1RD_---0LG_1LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6759_24 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD1RD_0RA1LE_1LD1LF_0LD0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LC_0RD1LD_0LA1RE_1RD1RF_0RD0RB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
