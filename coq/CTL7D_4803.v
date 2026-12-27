(* CTL7D_4803.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4803) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_00 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0RC_1LA0LE_0RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0LC_1RA0RE_0LG0RE_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_01 : ~halts (TM_from_str "1RB0LC_1LA0LG_0RD1LE_1RE---_1LG1RF_0RC1RB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_0LD1RE_1LE---_1RG1LF_0LC1LB_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_02 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD0LF_1LE0LB_1RF---_1RG1RF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD0RF_1RE0RB_1LF---_1LG1LF_1RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4803_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LA_0RE1RD_1LF0RC_1LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RA_0LE1LD_1RF0LC_1RE1RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0RC_1LE0RG_1LA0LE_1LG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0LC_1RE0LG_1RA0RE_1RG---_1LD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LF_0LE0RE_0RF0LC_1LB---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0RF_0RE0LE_0LF0RC_1RB---_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0RG_1LE0RG_1LA0LE_0RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0LG_1RE0LG_1RA0RE_0LG---_1LD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_07 : ~halts (TM_from_str "1RB0LC_1LB1RC_1LE0RD_1LA0RA_0LA1LF_---1LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1RE0LD_1RA0LA_0RA1RF_---1RG_1RE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_08 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD1LB_1RA0RD_1LF1RF_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0RD1RB_1LA0LD_1RF1LF_0LD0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF1LD_1LE1LA_1RD0LG_1RA---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF1RD_1RE1RA_1LD0RG_1LA---_0RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RE1LD_1LA0LF_0RD1RB_0LA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LE1RD_1RA0RF_0LD1LB_0RA1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_0LE1RD_1LG0RF_1RE0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_0RE1LD_1RG0LF_1LE0LC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LC_1RA1LD_1RF0LD_1RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RC_1LA1RD_1LF0RD_1LB1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LB1LF_0RA0RA_0LG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RB1RF_0LA0LA_0RG0RG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LB1LF_0RA0RA_0LG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RB1RF_0LA0LA_0RG1RG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_15 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_---1LE_0LF0LA_0RG0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_---1RE_0RF0RA_0LG0RF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_16 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RG0RD_0RB0LE_0LF---_1LB0LG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LG0LD_0LB0RE_0RF---_1RB0RG_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_17 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RF1LA_0RB0LE_1LD0LE_0LF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LF1RA_0LB0RE_1RD0RE_0RF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG1LA_0RF0LE_---1RF_1LC1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RG1RA_0LF0RE_---1LF_1RC1LF_0LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_19 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE0LD_1LC1LF_1RF0RC_1LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE0RD_1RC1RF_1LF0LC_1RG0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_20 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LC_0RE1LG_1LA0RF_1RG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RC_0LE1RG_1RA0LF_1LG0RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_21 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LD_0RA0LE_1LF1RA_1LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LD0RD_0LA0RE_1RF1LA_1RD1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_---0LD_1LE0LD_1LA1LE_1RA0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_---0RD_1RE0RD_1RA1RE_1LA0LG_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4803_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_0RB1LE_1RG0LB_0RA0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1LD_0LB1RE_1LG0RB_0LA0LE_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4803_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RA1LD_0RE0LA_0RF1LF_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LA1RD_0LE0RA_0LF1RF_1RA1LF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
