(* CTL7D_4908.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4908) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_00 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD---_1RE0RA_1LF0RG_0LA1LA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD---_1LE0LA_1RF0LG_0RA1RA_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4908_01 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RA_0RE0RG_0LE1LB_0LA1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD0LA_0LE0LG_0RE1RB_0RA1RF_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_02 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1RA_1RE0RB_1LC1RD_0LA1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD1LA_1LE0LB_1RC1LD_0RA1RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_---1LE_1LG1LA_1LA0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_---1RE_1RG1RA_1RA0RG_1RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_0RG1RE_1LF---_1LA0LA_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_0LG1LE_1RF---_1RA0RA_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE1RG_1LE1LA_0LA1RD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE1LG_1RE1RA_0RA1LD_1LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4908_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RA_0RE0RG_0LE1LA_0LA1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LA_0LE0LG_0RE1RA_0RA1RF_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1LA_1LE0RE_1RF---_1LA0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1RA_1RE0LE_1LF---_1RA0RG_1RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RC1LE_0LG0LC_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LC1RE_0RG0RC_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RE_1LE0LA_0LA1RB_---1LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LE_1RE0RA_0RA1LB_---1RG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_10 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1RE1RB_0LB1LE_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD1LG_1LE1LB_0RB1RE_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4908_11 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_0RE1RD_1LF0RA_1LG0LB_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD---_0LE1LD_1RF0LA_1RG0RB_0RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4908_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RA_0RE0RB_0LE1LA_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LA_0LE0LB_0RE1RA_0RA1RF_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4908_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD---_0RE1RD_1LF0RA_1LA0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD---_0LE1LD_1RF0LA_1RA0LG_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD---_0RF1LE_0LG0RB_1LC1RD_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD---_0LF1RE_0RG0LB_1RC1LD_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_15 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD0LG_0LE0RG_1LA1LG_---0RD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD0RG_0RE0LG_1RA1RG_---0LD_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_16 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD0LG_0LE0RG_1LA1LG_---1LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD0RG_0RE0LG_1RA1RG_---1RA_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4908_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LB1LG_1RE0RA_1LA1RB_1LC1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RB1RG_1LE0LA_1RA1LB_1RC1RF_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RB_0LE1LE_0RA0LD_0LA1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LB_0RE1RE_0LA0RD_0RA1RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LA_0RE---_1LF1RA_1LA0LC_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0RA_0LE---_1RF1LA_1RA0RC_0LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_20 : ~halts (TM_from_str "1RB0LG_0LC---_0RA0LD_1RE0LG_1RF0RD_1LC0RC_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0LA0RD_1LE0RG_1LF0LD_1RC0LC_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4908_21 : ~halts (TM_from_str "1RB0LG_0LC0LD_0RF0RD_1LE0RG_0LB0LE_1RG---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_0LF0LD_1RE0LG_0RB0RE_1LG---_1LA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_22 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE0LF_1LB1RA_1RG1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE0RF_1RB1LA_1LG1LG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_23 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_0LF0RE_1RA1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_0RF0LE_1LA1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4908_24 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LF_1LB1RA_1RD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RF_1RB1LA_1LD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
