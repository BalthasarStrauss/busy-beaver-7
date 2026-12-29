(* CTL7D_6865.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6865) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_00 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0LG_0LF0LE_1LG0LD_1RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0RG_0RF0RE_1RG0RD_1LG---_0LG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_01 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1LA_0LE0LC_1RF0RG_1RA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1RA_0RE0RC_1LF0LG_1LA0LE_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_02 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RA_0LE0RF_1LA0LB_0RG---_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LA_0RE0LF_1RA0RB_0LG---_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_03 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1RA_0LE0RE_0RG0LB_1LA---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD1LA_0RE0LE_0LG0RB_1RA---_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_04 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LE1RD_1RC0RA_---1RF_1LA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1RE1LD_1LC0LA_---1LF_1RA0RG_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_1LE0LG_0RF0RE_1RA1LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_1RE0RG_0LF0LE_1LA1RA_0RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6865_06 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LA0RD_1RE0LG_0RC1RG_1RC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RA0LD_1LE0RG_0LC1LG_1LC0RA_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_07 : ~halts (TM_from_str "1RB0LB_0LC1RB_---1RD_0LE0LA_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LB_---1LD_0RE0RA_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_08 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA0RG_1RC1LE_1LD0LF_0LD---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA0LG_1LC1RE_1RD0RF_0RD---_0LA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_10 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RF_0LE1RD_1RB1LA_0RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LF_0RE1LD_1LB1RA_0LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_11 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RE0LD_1RC---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LE0RD_1LC---_0LE0LF_1RG0RC_0RG1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_12 : ~halts (TM_from_str "1RB0LB_1LC0LC_1RE1LD_0RB0RA_1RF0RG_1RB1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RC_1LE1RD_0LB0LA_1LF0LG_1LB1LD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_13 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LD1LB_1LE1RE_1RF0RA_---1RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_0RD1RB_1RE1LE_1LF0LA_---1LG_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_14 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0RD_1LC1LE_0LF0LG_1RA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0LD_1RC1RE_0RF0RG_1LA0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_15 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_1LA1RE_0RB0RF_1LC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RD_1RA1LE_0LB0LF_1RC0LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_16 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_1LA1RE_0RB0RF_1LD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RD_1RA1LE_0LB0LF_1RD0LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6865_17 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RF1RE_0RG0RC_0RB1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LF1LE_0LG0LC_0LB1RE_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_18 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE0LD_1LE1LD_0RA0RG_1RA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0RE0RD_1RE1RD_0LA0LG_1LA1RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_19 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LC1LD_1RG1RA_1RA1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE0RD_1RC1RD_1LG1LA_1LA1LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6865_20 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LD0LC_1RE0LD_0RG1RF_1RG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_1RD0RC_1LE0RD_0LG1LF_1LG---_1LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_21 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LB_1LE0LG_0RF0RG_---1RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RB_1RE0RG_0LF0LG_---1LA_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_22 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LD_1LE0LG_0RF0RG_---1RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RD_1RE0RG_0LF0LG_---1LA_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_23 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RB0LD_1LE1RC_1LC0LE_0RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LB0RD_1RE1LC_1RC0RE_0LA1LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6865_24 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC0LB_0RB0RF_0RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC0RB_0LB0LF_0LA0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
