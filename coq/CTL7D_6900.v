(* CTL7D_6900.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6900) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6900_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RA0LD_0RE0LD_0LB1RE_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LA0RD_0LE0RD_0RB1LE_0LD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_01 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_---1RE_1RF0LD_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_---1LE_1LF0RD_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1LF1RE_0RD0RD_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1RF1LE_0LD0LD_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1LF1RE_0RD1RF_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1RF1LE_0LD1LF_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1LD_1LC0LG_0RA1LE_0LC---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1RD_1RC0RG_0LA1RE_0RC---_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_07 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RC_0RE1LA_1LE1LB_0RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LC_0LE1RA_1RE1RB_0LG1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_08 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RE_1RC0LE_1RB1LF_0LG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LE_1LC0RE_1LB1RF_0RG---_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA1LG_1LD1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA1RG_1RD1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_10 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RE_1LF0LG_0RA1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LE_1RF0RG_0LA1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LB0LE_1LB0LC_1LG---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LA_0RB0RE_1RB0RC_1RG---_0RE0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6900_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RG_0LA---_0LE0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LC_1RE1LG_0RA---_0RE0RG_1RA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD1LB_1LE1LD_1RF0LC_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0RD1RB_1RE1RD_1LF0RC_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6900_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_0RE1LD_0RA1RA_1RE1LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_0LE1RD_0LA1LA_1LE1RG_0RD1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_15 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD1RG_1LE1LA_0LF1LE_0LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD1LG_1RE1RA_0RF1RE_0RA0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_16 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_1LE0LC_0RA0LD_1LA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_1RE0RC_0LA0RD_1RA0RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6900_17 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RA_1RE1RB_1LA0LA_1RD1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LA_1LE1LB_1RA0RA_1LD1RA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_18 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA0LD_1LE0LG_0LF0LD_1RA1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA0RD_1RE0RG_0RF0RD_1LA1RD_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_19 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LE1LD_1LC0RF_1RF---_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0RE1RD_1RC0LF_1LF---_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_20 : ~halts (TM_from_str "1RB0LG_0LC1RF_0LD1LC_0RE0RB_1RB---_1RA0RD_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_0RD1RC_0LE0LB_1LB---_1LA0LD_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6900_21 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD---_1RE0LE_1RA1LF_1LG1LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD---_1LE0RE_1LA1RF_1RG1RF_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6900_22 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RA_1RE0LE_0LC1LF_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LA_1LE0RE_0RC1RF_1LC0RD_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6900_23 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD---_1LE0RE_1LF0RD_1LA1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD---_1RE0LE_1RF0LD_1RA1RG_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6900_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0LD1RE_0RE1RF_0RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0RD1LE_0LE1LF_0LG---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
