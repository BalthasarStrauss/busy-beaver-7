(* CTL7D_5715.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5715) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LB1RD_0RE1RC_1LA1RG_1LA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RB1LD_0LE1LC_1RA1LG_1RA0RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LE0RE_0LA0LF_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RE0LE_0RA0RF_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1LF_1LA---_0RB0RE_0LF1RA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1RF_1RA---_0LB0LE_0RF1LA_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1LG---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1RG---_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1RG---_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1LG---_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0LA_1LD1RE_1RG1LF_0LB1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD0RA_1RD1LE_1LG1RF_0RB1LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5715_06 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LG1LD_1RE0RD_1LB0RD_0LA---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_0RG1RD_1LE0LD_1RB0LD_0RA---_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5715_07 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LG1LD_1RE0RD_1LB0RD_0RC---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_0RG1RD_1LE0LD_1RB0LD_0LC---_0RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RB0LD_1LA---_0LF0RC_0LG0LD_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LB0RD_1RA---_0RF0LC_0RG0RD_1LC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA1LF_0LC0RA_1RG---_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_1RA1RF_0RC0LA_1LG---_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD0LB_1RG1LE_1LF1RA_---1LG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD0RB_1LG1RE_1RF1LA_---1RG_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RC1LA_0LF1LG_1RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LA0RD_0LC1RA_0RF1RG_1LA0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LB_1LA0RD_0RB1LF_1LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD0RB_1RA0LD_0LB1RF_1RD0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0RC_0RB1RD_---0LF_1LB0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0LC_0LB1LD_---0RF_1RB0RG_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LB1LA_0RF1RA_1RG0RD_0RE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RB1RA_0LF1LA_1LG0LD_0LE0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5715_15 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LE_1LB1RA_0LA1LF_0RG1LG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RE_1RB1LA_0RA1RF_0LG1RG_0LC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5715_16 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LD_1LB1RA_0LA1LF_0RG1LG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RD_1RB1LA_0RA1RF_0LG1RG_1LF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD---_1LF1RE_1RD0RE_1LG1LD_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD---_1RF1LE_1LD0LE_1RG1RD_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5715_18 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD0LB_1RF1LE_1RG0LA_0RB---_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD0RB_1LF1RE_1LG0RA_0LB---_1RE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_19 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RF_0LD1RA_1LE0RC_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LF_0RD1LA_1RE0LC_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LA_1RA1LC_1LF0RD_1LG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RA_1LA1RC_1RF0LD_1RG0RA_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_21 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RF_1RG1LE_0RA0LB_1RD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD0LF_1LG1RE_0LA0RB_1LD1LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5715_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0LC_1LB0RF_0LD1LF_0RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0RC_1RB0LF_0RD1RF_0LG1RE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5715_23 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RB_1LB---_0LA1LF_0RG1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LB_1RB---_0RA1RF_0LG1RG_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5715_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0RB_---1LA_1LF0LG_0RC1LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0RD0LB_---1RA_1RF0RG_0LC1RC_0LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
