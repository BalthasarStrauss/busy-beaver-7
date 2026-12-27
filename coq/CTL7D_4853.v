(* CTL7D_4853.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4853) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_00 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD1LC_1RF1LA_0LC1LA_0RG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_0LD1RC_1LF1RA_0RC1RA_0LG0LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4853_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_---0RD_1LE1RA_1LF0LE_1RD1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_---0LD_1RE1LA_1RF0RE_1LD1RG_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RD1LC_1RG0RE_0RF1LB_1LF1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LD1RC_1LG0LE_0LF1RB_1RF1RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA1RA_0RF0LA_1LG0LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA1LA_0LF0RA_1RG0RA_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4853_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LE_1LA---_1RA1LF_0RD0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RE_1RA---_1LA1RF_0LD0RG_0RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_1LA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_1RA0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RC_0LA1LA_1RF1LF_0LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LC_0RA1RA_1LF1RF_0RG0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA0LE_1LD1LA_1RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RA0RE_1RD1RA_1LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA1RE_1LD1LA_1RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RA1LE_1RD1RA_1LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_1LE---_0RC1LF_0LA0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LA_1RE---_0LC1RF_0RA0RG_0LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0LA_1LE0RF_---1LF_1RG1RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0RA_1RE0LF_---1RF_1LG1LD_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_11 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1LE_1LE1LF_0RA1LD_0LD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1RE_1RE1RF_0LA1RD_0RD1RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_12 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RB_1LE1LF_0RC1LD_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LB_1RE1RF_0LC1RD_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_13 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RE_1LE1LF_0RA1LD_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LE_1RE1RF_0LA1RD_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4853_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_0LA---_1RF0LA_1LG0LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LE_0RA---_1LF0RA_1RG0RG_0LE1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_15 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LC1RD_---1LA_1LA0LA_0LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RC1LD_---1RA_1RA0RA_0RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_16 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_1RD1LE_1LA0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LD_1LD1RE_1RA0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_17 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG1LD_---1LA_1LF1LA_0RB1LC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG1RD_---1RA_1RF1RA_0LB1RC_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_18 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1LD_1LE0LD_1RF0LG_1RA0RE_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LG1RD_1RE0RD_1LF0RG_1LA0LE_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4853_19 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RE0LD_1LB0RG_1LB1RF_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LE0RD_1RB0LG_1RB1LF_0LE1LG_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_20 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RE1LD_0LE---_0RB0RF_1LG0RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LE1RD_0RE---_0LB0LF_1RG0LA_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_21 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE1RD_0RF1RC_1LA0LA_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE1LD_0LF1LC_1RA0RA_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_22 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE1RD_0RF1RC_1LA0LA_0LA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE1LD_0LF1LC_1RA0RA_0RA1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_23 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0RC_1LA0LF_1LA1RC_1LG1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0LC_1RA0RF_1RA1LC_1RG1RB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4853_24 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1LA_1RD1LG_0RE0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1RA_1LD1RG_0LE0LD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
