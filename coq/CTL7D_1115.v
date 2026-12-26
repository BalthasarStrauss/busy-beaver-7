(* CTL7D_1115.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1115) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1115_00 : ~halts (TM_from_str "1RB1LE_1LB0LC_1LA1RD_1RE0RG_1RC1LF_1RC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1RA1LD_1LE0LG_1LC1RF_1LC0RE_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1115_01 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LF_1RE0RG_1RB0RC_0RA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RF_1LE0LG_1LB0LC_0LA1RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1115_02 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LF_1RE0RG_1RB0RC_0RE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RF_1LE0LG_1LB0LC_0LE1RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1115_03 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LF_1RE1RG_1RB0RC_0RA1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RF_1LE1LG_1LB0LC_0LA1RA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1115_04 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0RF_1RA1RG_0LA1RF_0LE0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0LF_1LA1LG_0RA1LF_0RE0LD_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_05 : ~halts (TM_from_str "1RB1LE_1LB0RC_0LD1LC_1RE1LC_0RF1LG_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0RD1RC_1LE1RC_0LF1RG_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_06 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RE1LD_1LC0LG_---1RF_0RD1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0LE1RD_1RC0RG_---1LF_0LD1LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_07 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD1LC_1LA0RC_1LF0LG_---1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LD1RC_1RA0LC_1RF0RG_---1LA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_08 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RE1LD_0LC1LD_0RF1LG_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LE1RD_0RC1RD_0LF1RG_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_09 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RG1RD_1LA1RB_0RF0LC_---1LD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LG1LD_1RA1LB_0LF0RC_---1RD_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_10 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LA0RD_0RE1RC_0LA0LF_1RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1RA0LD_0LE1LC_0RA0RF_1LD0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_11 : ~halts (TM_from_str "1RB1LE_1LB1RC_---0RD_1LE0RE_1LF0LA_1LA1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_---0LD_1RE0LE_1RF0RA_1RA1RG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_12 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LA0RD_1LC1RB_0LA1LF_0LG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1RA0LD_1RC1LB_0RA1RF_0RG1RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_13 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LA0RD_1RC1LD_1LF0LG_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1RA0LD_1LC1RD_1RF0RG_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_14 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LA0RD_1RC1LD_1LF0LG_---1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1RA0LD_1LC1RD_1RF0RG_---1LA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_15 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RE0RD_0LC1RB_1LA1LF_0LE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1LE0LD_0RC1LB_1RA1RF_0RE1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1115_16 : ~halts (TM_from_str "1RB1LE_1LC---_0LD0LC_1RD1RE_0LA1RF_0RE0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0RD0RC_1LD1LE_0RA1LF_0LE0LG_1LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_17 : ~halts (TM_from_str "1RB1LE_1LC---_0LF1LD_0RA1LC_1RF1RE_0RG0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0RF1RD_0LA1RC_1LF1LE_0LG0RD_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_18 : ~halts (TM_from_str "1RB1LE_1LC---_0RA1LD_0LE0LG_0RF1LD_1RF1RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LA1RD_0RE0RG_0LF1RD_1LF1LC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_19 : ~halts (TM_from_str "1RB1LE_1LC---_1LA0RD_1RC1LD_1LF0LG_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RA0LD_1LC1RD_1RF0RG_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_20 : ~halts (TM_from_str "1RB1LE_1LC---_1LA0RD_1RD1RC_1RF1LF_1LD0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RA0LD_1LD1LC_1LF1RF_1RD0RG_1RC0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_21 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_22 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0LD_1RE0LC_1RF0RD_1LG0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RD0RD_1LE0RC_1LF0LD_1RG0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_23 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0LD_1RE0LG_1RF0RD_1LC0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LA0RD_1LE0RG_1LF0LD_1RC0LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1115_24 : ~halts (TM_from_str "1RB1LE_1LC---_1RD0LC_1LD0LE_1RF1LG_0RG0RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LD0RC_1RD0RE_1LF1RG_0LG0LE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
