(* CTL7D_4897.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4897) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_00 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD0LD_1RE1LA_0LF0RG_1LC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1LD0RD_1LE1RA_0RF0LG_1RC1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD0RE_1LE0LB_1RG0LF_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1LD0LE_1RE0RB_1LG0RF_1RA0RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD0RE_1LE0RC_0RG0LF_1LA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1LD0LE_1RE0LC_0LG0RF_1RA0RF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4897_03 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1LE_0LA1LD_1RF---_1RB1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1RE_0RA1RD_1LF---_1LB1LG_1LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4897_04 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1RE_0LE0LG_0RA0RF_1RG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1LE_0RE0RG_0LA0LF_1LG---_1RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_05 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0LB_0RG0LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0RB_0LG0RF_1RA0RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_06 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0RC_1RG0LF_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0LC_1LG0RF_1RA0RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_07 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0LB_1LA0LE_0LB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0RB_1RA0RE_0RB1LG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RG_1LA1LD_1RF0RG_1RC---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LG_1RA1RD_1LF0LG_1LC---_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RB1LE_0RF1LG_1LC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RA_0LB1RE_0LF1RG_1RC1LF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_1LE0LA_1LC1RF_0RA0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_1RE0RA_1RC1LF_0LA0LG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0RC_0LG1RF_0RB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0LC_0RG1LF_0LB0RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0RC_1LE0RG_1LA0LE_1LC---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0LC_1RE0LG_1RA0RE_1RC---_1LD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RG_1LA1LD_1RF0RG_1RC---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0LG_1RA1RD_1LF0LG_1LC---_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0RG_1LA1LD_1RF0RG_1RC---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0LG_1RA1RD_1LF0LG_1LC---_1LE0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_15 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LA_1RE0LF_1LC1RE_0LG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RA_1LE0RF_1RC1LE_0RG0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_16 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0RC_1LE0LB_1LA0LE_0RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0LC_1RE0RB_1RA0RE_0LG---_1LD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_17 : ~halts (TM_from_str "1RB0LC_1LC---_1LE1RD_1RA1RC_0LG0LF_0RB0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RE1LD_1LA1LC_0RG0RF_0LB0RE_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_18 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD1LB_1RA0RD_1LF1RF_0RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0RD1RB_1LA0LD_1RF1LF_0LD1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_19 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RB0RE_1RF---_0RG1LG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LB0LE_1LF---_0LG1RG_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_20 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_1LE1LA_0RF---_1RD0RB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG0RD_1RE1RA_0LF---_1LD0LB_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LD_1LA0LB_0RF1RB_1RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RD_1RA0RB_0LF1LB_1LG---_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4897_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA1LD_1RB1RE_0LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA1RD_1LB1LE_0RG0RB_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_23 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1RD_0RA0LE_1LD1LE_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1LD_0LA0RE_1RD1RE_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4897_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LC_0RD1RF_0RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE0RC_0LD1LF_0LB1LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
