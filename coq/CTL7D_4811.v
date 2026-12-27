(* CTL7D_4811.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4811) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4811_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RD_1LE0LD_1RA0RE_---0LG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LD_1RE0RD_1LA0LE_---0RG_1RA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB1RE_1LB0LB_1RF0RC_1LG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB1LE_1RB0RB_1LF0LC_1RG0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1RA_1LA0LD_1RE0RB_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1LA_1RA0RD_1LE0LB_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1RE1RB_0LB0RB_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD1LG_1LE1LB_0RB0LB_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4811_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_0RE1RD_1LF0RA_1LG0LB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD---_0LE1LD_1RF0LA_1RG0RB_1LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4811_05 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_0RE1RD_1LF0RA_1LG0LB_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD---_0LE1LD_1RF0LA_1RG0RB_1LG1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1LC_0LG0RE_1LF1RB_1LA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD1RC_0RG0LE_1RF1LB_1RA1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1RC_0RC1LE_---1LA_1LG1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB1LC_0LC1RE_---1RA_1RG1RA_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD---_0RE0RA_1LF1RD_1LA1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD---_0LE0LA_1RF1LD_1RA1RG_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RG_1RE1LE_1RA0LD_1RA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LG_1LE1RE_1LA0RD_1LA1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RG_1RF1LE_1RA0LD_0LB1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LG_1LF1RE_1LA0RD_0RB1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1LC_---0RE_1LF1RB_1LA1LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1RC_---0LE_1RF1LB_1RA1RC_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_12 : ~halts (TM_from_str "1RB0LG_0LB1RC_0RD0RA_1RE0LA_1RF1RA_1RG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_0LD0LA_1LE0RA_1LF1LA_1LG---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_13 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_1RC1RF_0LF1LF_0RA0LE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE1LD_1LC1LF_0RF1RF_0LA0RE_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_14 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF0RD_1RE---_0RC1LA_1LG0LB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF0LD_1LE---_0LC1RA_1RG0RB_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_15 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RA1LD_1LE1LD_0LC0LA_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0LA1RD_1RE1RD_0RC0RA_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_16 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LC1LD_1RE1RA_---1RF_1LB0RC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RC1RD_1LE1LA_---1LF_1RB0LC_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_17 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE0LA_0RA1LF_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1RC_0RE0RA_0LA1RF_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_18 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RD1LC_1RA1LE_---0LF_0RB0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_1LD1RC_1LA1RE_---0RF_0LB0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4811_19 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF1RB_1LA0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF1LB_1RA0RF_1LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4811_20 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF1RB_1LA0LF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF1LB_1RA0RF_1LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_21 : ~halts (TM_from_str "1RB0LG_0LC1RF_0LE1LD_1LC---_1RC1RF_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_0RE1RD_1RC---_1LC1LF_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_22 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1LC_1LE0RA_---0LC_0LA1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1RC_1RE0LA_---0RC_0RA1RG_1RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4811_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1RE0LF_1LD0RF_---1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1LE0RF_1RD0LF_---1RG_1RA0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4811_24 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RF_0LD1LA_1RF0LG_1RB---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LF_0RD1RA_1LF0RG_1LB---_0RE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
