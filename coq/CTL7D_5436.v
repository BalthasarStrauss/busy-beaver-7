(* CTL7D_5436.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5436) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LE_0RC1LA_1LD1LB_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RE_0LC1RA_1RD1RB_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LD1LE_1LA1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RD1RE_1RA1RE_---1LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LD_0RA1RA_1LA1LE_0RC1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1RD_0LA1LA_1RA1RE_0LC1LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5436_04 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RD_0LE1LC_1RF0LF_0RG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LD_0RE1RC_1LF0RF_0LG0RD_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5436_05 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LF_0LA1RG_1LD0RF_1RE0RA_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RF_0RA1LG_1RD0LF_1LE0LA_0RA0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_06 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LE1LD_1LC0RG_0RF0LB_1RD1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_1RE1RD_1RC0LG_0LF0RB_1LD1LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5436_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LD_1LE---_1RA0LB_0RE0LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RD_1RE---_1LA0RB_0LE0RG_1LE1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5436_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1RE0RB_1LF0RD_1RC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RA_1LE0LB_1RF0LD_1LC0RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5436_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1LC1LB_1RF1RA_0LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1RC1RB_1LF1LA_0RB1LG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RF1LA_0RB1RE_1RA1RB_0LG1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LF1RA_0LB1LE_1LA1LB_0RG1RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0RD_---0RE_1LA0RG_1LC0LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0LD_---0LE_1RA0LG_1RC0RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_12 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD1RD_1RE1RB_1RF0RG_1LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD1LD_1LE1LB_1LF0LG_1RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_13 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1LE1LF_1RC1LD_1RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1RE1RF_1LC1RD_1LB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5436_14 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD---_1LE1LD_0RF0LD_1RG1RA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD---_1RE1RD_0LF0RD_1LG1LA_0RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_15 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD1RA_1LE0LF_0LF1LA_1LB1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD1LA_1RE0RF_0RF1RA_1RB1RE_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_16 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1RA_0LE1LG_0RA1RF_1LD---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1LA_0RE1RG_0LA1LF_1RD---_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_17 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1LA_1LE0LA_0RD0RF_---1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD1RA_1RE0RA_0LD0LF_---1LG_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5436_18 : ~halts (TM_from_str "1RB0LG_1RC0LB_1RD0LD_1RE0RC_1LF0RB_---0LA_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1LD0RD_1LE0LC_1RF0LB_---0RA_1RE1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RB_0LE0RB_1RF---_1LG0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LB_0RE0LB_1LF---_1RG0LE_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_1LE0LC_0LF0LD_0RB0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_1RE0RC_0RF0RD_0LB0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5436_21 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RE_1LF0LB_1LC0RC_0LA1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LE_1RF0RB_1RC0LC_0RA1LB_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5436_22 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD---_1LA0LA_0RF1RA_0LD0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0LD---_1RA0RA_0LF1LA_0RD0LD_0RA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5436_23 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LD0LB_0RE0LE_1LD1LF_0RG---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0RD0RB_0LE0RE_1RD1RF_0LG---_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5436_24 : ~halts (TM_from_str "1RB0RA_1LC1RB_0RA0LD_1LE0LF_1RC0RB_1RE0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_0LA0RD_1RE0RF_1LC0LB_1LE0RG_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
