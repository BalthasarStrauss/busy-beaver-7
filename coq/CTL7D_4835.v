(* CTL7D_4835.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4835) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_00 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD1RA_0LE1LE_1RF0LD_1RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD1LA_0RE1RE_1LF0RD_1LG0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_01 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RE_1LG1LC_0RG0LB_0LD---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LE_1RG1RC_0LG0RB_0RD---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4835_02 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1RG0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1LG0LF_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_03 : ~halts (TM_from_str "1RB1RC_1RC1LE_0RD1RF_1RE1RD_1LB0LB_---0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_0LD1LF_1LE1LD_1RB0RB_---0LG_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_04 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0RA_1LB1RD_0RF0LF_---1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD0LA_1RB1LD_0LF0RF_---1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_05 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_1RG0LF_1LB1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_1LG0RF_1RB1RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_06 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LF0LF_1LB1LC_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RF0RF_1RB1RC_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_07 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG0RF_0LE---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG0LF_0RE---_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_08 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG0RF_0RF0LB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG0LF_0LF0RB_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_09 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG0RF_1RF0LA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG0LF_1LF0RA_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_10 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0RE_0LF1LE_0LG0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0LE_0RF1RE_0RG0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_11 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_0LF0LE_0LG1RD_---0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_0RF0RE_0RG1LD_---0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_12 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1LD_1RE1LG_1RA0RF_1RE0LA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RF1RD_1LE1RG_1LA0LF_1LE0RA_1LF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_13 : ~halts (TM_from_str "1RB1RD_0LC1LD_---0RD_1LE0RA_1LF1LG_1RD0LA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RD_---0LD_1RE0LA_1RF1RG_1LD0RA_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_14 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LE0RD_1LB0RE_1RF0LE_1RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LD_1RE0LD_1RB0LE_1LF0RE_1LA1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4835_15 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD---_1LE0RD_0LE1LA_0RG0LA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD---_1RE0LD_0RE1RA_0LG0RA_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4835_16 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_0LG0LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_0RG0RF_1RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4835_17 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_1RG0LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_1LG0RF_0RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4835_18 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LG0RF_1RA---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RG0LF_1LA---_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4835_19 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA---_1LF0RD_1LG0LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA---_1RF0LD_1RG0RF_1RA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4835_20 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0LE---_1LA1RC_1LG0RC_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0RE---_1RA1LC_1RG0LC_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_21 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LD0LB_1RE0LC_1RF0RD_---1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RD0RB_1LE0RC_1LF0LD_---1LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_22 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LC0RG_0RF1LB_---1LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA0RB_0RC0LG_0LF1RB_---1RA_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_23 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA1LD_0RE0LE_1LF1RE_---1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA1RD_0LE0RE_1RF1LE_---1RG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4835_24 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LD_0RE0LC_0RF0LF_0LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RD_0LE0RC_0LF0RF_0RG---_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
