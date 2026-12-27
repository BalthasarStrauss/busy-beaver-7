(* CTL7D_4362.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4362) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_00 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD---_1LE1LD_0LF0LE_1RF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD---_1RE1RD_0RF0RE_1LF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_02 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LF0RA_1LD1LF_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RF0LA_1RD1RF_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_03 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LF0RA_1LD1LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RF0LA_1RD1RF_0RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1LD_0LF0LC_0LD0LE_1RF0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1RD_0RF0RC_0RD0RE_1LF0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_05 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LF0LD_0LG0RE_1LC1RD_1LA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1RF0RD_0RG0LE_1RC1LD_1RA0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4362_06 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_1RE0RD_1LF1RB_1LC0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LA0RD_1LE0LD_1RF1LB_1RC0RF_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_07 : ~halts (TM_from_str "1RB1RC_1LA1RC_1RF0RD_1LE0LF_0LF0LD_0RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LC_1LF0LD_1RE0RF_0RF0RD_0LA1LG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4362_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RA1LD_0LF0RB_1LF1RB_---0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1LA1RD_0RF0LB_1RF1LB_---0RG_1RC0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD1LC_1LE0LC_1RE0RB_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RD1RC_1RE0RC_1LE0LB_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4362_10 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RB_1LE0LD_1LF0LC_1LG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LB_1RE0RD_1RF0RC_1RG1LD_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4362_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE0RG_0LC1LG_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF1RD_1RE0LG_0RC1RG_0LA0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_12 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RF0RD_1LC1LE_1LB0RG_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LF0LD_1RC1RE_1RB0LG_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_13 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA1RE_0RC0RG_0LB1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_1LA1LE_0LC0LG_0RB1RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4362_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0RD_---1LE_0LF0LE_1RC0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0LD_---1RE_0RF0RE_1LC0RG_1RE0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_15 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RE0LD_0LC1LB_0RF0RG_1LC---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LE0RD_0RC1RB_0LF0LG_1RC---_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_16 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RE0LD_0LC1LB_1RF0RG_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LE0RD_0RC1RB_1LF0LG_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_17 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LD_1RA0LE_1RF0LD_0RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RD_1LA0RE_1LF0RD_0LG1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_18 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD1LB_1LE0RA_0LF0LD_1LG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RD1RB_1RE0LA_0RF0RD_1RG0RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_19 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0LE0LC_1RA---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_0RE0RC_1LA---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4362_20 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RA0LD_1LE0RF_0LC0LE_1RG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LA0RD_1RE0LF_0RC0RE_1LG---_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4362_21 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1LC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1RC1LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_22 : ~halts (TM_from_str "1RB1RD_0RC1RG_1RD1RB_0LE---_0LA1LF_1LE0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_1LD1LB_0RE---_0RA1RF_1RE0RF_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_23 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RD1RE_0LF0RA_0LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LD1LE_0RF0LA_0RC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4362_24 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE0LD_1LB0RG_0RF0RC_1LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE0RD_1RB0LG_0LF0LC_1RD0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
