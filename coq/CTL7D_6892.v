(* CTL7D_6892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6892_00 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RD_0RA1LE_0RG0LD_0RE1LE_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD1LD_0LA1RE_0LG0RD_0LE1RE_1RG0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_01 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_1LE0LC_1LF1RG_0LG0LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LE_1RE0RC_1RF1LG_0RG0RD_0LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RB1LE_1RF0LE_1LG0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LB1RE_1LF0RE_1RG0RD_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6892_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RE1LD_1RB0LF_1RA0LD_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_1LE1RD_1LB0RF_1LA0RD_0LD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_04 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1LE1LD_1RF0LC_0RA1RF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_1RE1RD_1LF0RC_0LA1LF_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_0LE0LD_0RA1RG_0RF0RA_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_0RE0RD_0LA1LG_0LF0LA_1LG0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RG_1LE1LB_0LE0LB_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LG_1RE1RB_0RE0RB_0RA0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_07 : ~halts (TM_from_str "1RB---_1RC1RB_1LC0LD_0LE1RE_0RF0RB_1RA0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RC0RD_0RE1LE_0LF0LB_1LA0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6892_08 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RB_1LE0LE_1RF0LD_0RF1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LB_1RE0RE_1LF0RD_0LF1LG_1LG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_09 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1RG0LE_1LF1RA_0RB0LC_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LB_1LG0RE_1RF1LA_0LB0RC_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6892_10 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1RG0LE_1LG1RF_1RB0LA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LB_1LG0RE_1RG1LF_1LB0RA_0RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_11 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0LB_0RE1RG_1LF0RD_1LC0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0RB_0LE1LG_1RF0LD_1RC0RF_1LA1RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_1RD1LC_1LB0RA_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_1LD1RC_1RB0LA_0LG0RD_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6892_13 : ~halts (TM_from_str "1RB0LA_0LC0LD_1RF1RD_1LE1LA_---0LB_0RF1RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1LF1LD_1RE1RA_---0RB_0LF1LG_1RD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_14 : ~halts (TM_from_str "1RB0LA_0RC0LC_0LD0RF_1LE---_0LB1LF_0RG1RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_0RD0LF_1RE---_0RB1RF_0LG1LA_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_15 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0LE_1RE0LF_1LA1LB_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0RE_1LE0RF_1RA1RB_1LG---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6892_16 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD1RG_0RE0RB_1LE1RF_---1LB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD1LG_0LE0LB_1RE1LF_---1RB_1LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_17 : ~halts (TM_from_str "1RB0LA_0RC1RA_1RD1LD_1LC1LE_0LF0RB_0LG---_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LA_1LD1RD_1RC1RE_0RF0LB_0RG---_0LG0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0LE_1LD1LE_0LF1LG_0RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0RE_1RD1RE_0RF1RG_0LA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_19 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LB0LB_0RB1LA_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LF_1RB0RB_0LB1RA_1LD1LG_0LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6892_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RA_1RE0LE_0LC1LF_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LA_1LE0RE_0RC1RF_1LC0RD_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6892_21 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD---_1RE1LF_1LA0RE_1LA0LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD---_1LE1RF_1RA0LE_1RA0RD_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6892_22 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_0LE---_1RF0LB_0RF1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_0RE---_1LF0RB_0LF1LG_1RC1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6892_23 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LC1RG_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RC1LG_0RG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6892_24 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LG0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RG0RB_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
