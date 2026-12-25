(* CTL7D_101.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0LD_1RE0LB_1RA---_1RC0LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0RD_1LE0RB_1LA---_1LC0RA_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0LD_0LB0RF_0LA0RD_1LB0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA0RD_0RB0LF_0RA0LD_1RB0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA1LD_1LE1LC_1RF0LB_1RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA1RD_1RE1RC_1LF0RB_1LA1LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_---1LD_0RE1LF_1LA1RD_1RG0LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_---1RD_0LE1RF_1RA1LD_1LG0RG_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_---1RD_1RB1LE_1RC0LF_1LG0LD_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_---1LD_1LB1RE_1LC0RF_1RG0RD_0LC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LE1LC_0RF0LF_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RC_1RE1RC_0LF0RF_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LD_1LA1RF_1LF0RD_0LG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RD_1RA1LF_1RF0LD_0RG---_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_101_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LE0LD_1LA1RF_0RB0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1RE0RD_1RA1LF_0LB0LG_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_101_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LE0LD_1LA1RF_0RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1RE0RD_1RA1LF_0LB1LG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_101_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LE0RG_1LA1RF_0RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1RE0LG_1RA1LF_0LB1LG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LG1LD_0RE0LF_1LA1RD_1LD0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RG1RD_0LE0RF_1RA1LD_1RD0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RF0LD_0LE1LA_0LC0RG_1RA1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LF0RD_0RE1RA_0RC0LG_1LA1RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB1LF_1LB1RG_1RF0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB1RF_1RB1LG_1LF0RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_101_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1LE0LG_0LF1LE_1RA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1RE0RG_0RF1RE_1LA1RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_15 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_0RE1LF_1RA0LF_0LD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_0LE1RF_1LA0RF_0RD0RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_0RE1LA_1LD0LB_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF1RD_0LE1RA_1RD0RB_0RD1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_17 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_1RD1LA_1LG0LB_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF1RD_1LD1RA_1RG0RB_0RD1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_1LE1LF_1RD1RC_1LE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_1RE1RF_1LD1LC_1RE1RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_19 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RA0LD_0RE0LB_1RF1LF_1RG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1LA0RD_0LE0RB_1LF1RF_1LG1LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_20 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RA0LF_1RA---_0LG1LD_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LA0RF_1LA---_0RG1RD_1LG0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_21 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LC_1RA0LD_1RE1RF_0RD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RC_1LA0RD_1LE1LF_0LD1LG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_22 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RF0LD_1RE0LG_1RB1LF_1RA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LF0RD_1LE0RG_1LB1RF_1LA1RE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_101_23 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RE1LD_0LC0RF_0LF0LD_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LE1RD_0RC0LF_0RF0RD_1LG1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_24 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA1LF_1RG0LF_1RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA1RF_1LG0RF_1LA0RE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
