(* CTL7D_4847.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4847) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_00 : ~halts (TM_from_str "1RB0LC_0LC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_01 : ~halts (TM_from_str "1RB0LC_0LC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_02 : ~halts (TM_from_str "1RB0LC_0LC0LB_1RE0LD_1LB0RE_1RF---_1RG1RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_1LE0RD_1RB0LE_1LF---_1LG1LE_1RA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4847_03 : ~halts (TM_from_str "1RB0LC_0LC0LE_---0RD_1RE0LG_1RF1RA_0LD0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RE_---0LD_1LE0RG_1LF1LA_0RD0LB_1RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_04 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA0LE_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA0RE_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_05 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1LD_1RG1RF_1LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1RD_1LG1LF_1RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF1LA_0RE1LG_1LB1RE_0RB1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RF1RA_0LE1RG_1RB1LE_0LB1RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_07 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE0LB_1LA0LE_1RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE0RB_1RA0RE_1LB1LG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_08 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LC1LC_0LF0LE_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LE_1RC1RC_0RF0RE_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_09 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LG_1LE0RF_1LA1LD_1LB1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RG_1RE0LF_1RA1RD_1RB1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RE_1LA0RA_1LG0RF_1LD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1LE_1RA0LA_1RG0LF_1RD0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_11 : ~halts (TM_from_str "1RB0LC_0RC1RB_0RD0RG_1LE0LA_0LF---_1LA0LF_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_0LD0LG_1RE0RA_0RF---_1RA0RF_0LD1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0LB_0RG0LF_1LA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0RB_0LG0RF_1RA0RF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_13 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0RC_0RG0LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0LC_0LG0RF_1RA0RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_14 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0RC_1LA0LE_0LB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0LC_1RA0RE_0RB1LG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4847_15 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LD_0RE1LF_1LC0RA_1LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RD_0LE1RF_1RC0LA_1RG0RD_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_16 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RB1LE_0RF0LG_1LC1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RA_0LB1RE_0LF0RG_1RC1LF_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_17 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RC1LD_0RF1LG_0LA1RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LE_1LC1RD_0LF1RG_0RA1LF_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_18 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0LA_1RF1RD_1LD1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0RA_1LF1LD_1RD1LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_19 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD---_0RE1LF_0RB1LG_0RA1RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD---_0LE1RF_0LB1RG_0LA1LE_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_20 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD0LA_0RE1RG_1LF1RD_1LC---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD0RA_0LE1LG_1RF1LD_1RC---_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_21 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD0LA_0RE1RG_1LF1RD_1LC---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD0RA_0LE1LG_1RF1LD_1RC---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_22 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD0LA_1LD1RE_0RB0RF_1LG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD0RA_1RD1LE_0LB0LF_1RG1LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4847_23 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0RA_1LE1RA_1LF1LG_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB0LA_1RE1LA_1RF1RG_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4847_24 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RE_1LE0RC_1RG0LF_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LE_1RE0LC_1LG0RF_1RA0RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
