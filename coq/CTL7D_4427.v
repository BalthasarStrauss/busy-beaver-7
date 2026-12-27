(* CTL7D_4427.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4427) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_00 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_1LE1LG_0RG1LF_0RD0RB_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_1RE1RG_0LG1RF_0LD0LB_0RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0RE1RB_1LF0RA_1LC1LB_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0LE1LB_1RF0LA_1RC1RB_0LF0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4427_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LG_1LE0LD_0LG1LF_1RE1RD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RG_1RE0RD_0RG1RF_1LE1LD_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4427_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RG_1LE0LD_0LG1LF_1RD0RE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LG_1RE0RD_0RG1RF_1LD0LE_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_04 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RE_1RE0LF_1LB1RC_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LE_1LE0RF_1RB1LC_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_05 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LF_0LD1LE_1LF0LE_1LA1RE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RF_0RD1RE_1RF0RE_1RA1LE_0LG0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4427_06 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_0LF1RG_1RE1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_0RF1LG_1LE1RA_0LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_07 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1RD_0RD0RB_0LE1LF_1LG0LF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RE1LD_0LD0LB_0RE1RF_1RG0RF_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_0LG1RE_0RF0LE_0RD0RF_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_0RG1LE_0LF0RE_0LD0LF_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4427_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0RD_1LC0LD_0RE0RF_1LG0LC_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0LD_1RC0RD_0LE0LF_1RG0RC_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_10 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RB_1LE0RB_---0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LB_1RE0LB_---0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_1RC0LB_0RG1LF_0LE0LA_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0RD_1LC0RB_0LG1RF_0RE0RA_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4427_12 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA0LD_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1RA0RD_0LE0LF_1RG0RD_0RG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_13 : ~halts (TM_from_str "1RB---_1RC1LG_1LC0LD_0LF1LE_0LB1LC_0RG1RB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RC0RD_0RF1RE_0RB1RC_0LG1LB_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LE0LD_0RC---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RE0RD_0LC---_1LF1RA_0LF1LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_15 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_1RE---_0LF1LA_1RG0RE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_1LE---_0RF1RA_1LG0LE_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_16 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RF_0LA0LE_1LA0LC_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LF_0RA0RE_1RA0RC_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_17 : ~halts (TM_from_str "1RB0LB_1RC0LB_0RD0RC_1LE0RF_0LE0LA_1LF1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RB_0LD0LC_1RE0LF_0RE0RA_1RF1LG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4427_18 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RG_0LE1LD_1RA0LC_0RA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LG_0RE1RD_1LA0RC_0LA0LE_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LE1LD_1RE1LF_---1LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RE1RD_1LE1RF_---1RC_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_20 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_1LC0LB_0LG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_1RC0RB_0RG0RF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE1RD_---1RE_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE1LD_---1LE_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_22 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LC0LD_---1LE_0RA0LG_1LG1RB_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RC0RD_---1RE_0LA0RG_1RG1LB_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_23 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RA_1RE1LD_0RB1RF_---1RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LA_1LE1RD_0LB1LF_---1LA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4427_24 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1LC1RA_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1RC1LA_1RG---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
