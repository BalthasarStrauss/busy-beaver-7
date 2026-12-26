(* CTL7D_1778.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1778) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_00 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD---_1LG0LE_1LD0RA_1LE0RD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD---_1RG0RE_1RD0LA_1RE0LD_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_01 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LA_1RA1LE_0LG0RB_---0RC_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RA_1LA1RE_0RG0LB_---0LC_0LB1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_02 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LB_1LE0LD_0RA0RF_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RB_1RE0RD_0LA0LF_0RA0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_03 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LB_1LE0LD_0RA1RG_0RA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RB_1RE0RD_0LA1LG_0LA---_1LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_04 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LG_0LA0RA_1LF---_0RB0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RG_0RA0LA_1RF---_0LB0RC_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_05 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RA_1LE0LD_0RA0RF_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0LA_1RE0RD_0LA0LF_0RA0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_06 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1LA_1LB1LD_---0RB_1RA0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1RA_1RB1RD_---0LB_1LA0RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_07 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1LE_0RB0LE_1LA0LC_1RD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1RE_0LB0RE_1RA0RC_1LD0LG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_08 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1LG_0LE0LD_1LA1RC_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1RG_0RE0RD_1RA1LC_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_09 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD---_1LE0RF_1LG0LD_1RA0LA_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD---_1RE0LF_1RG0RD_1LA0RA_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_10 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD0RF_1LF1LE_0LD1LD_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD0LF_1RF1RE_0RD1RD_1RA0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_11 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RE_1RA1LC_1LD0LF_0LD0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LE_1LA1RC_1RD0RF_0RD0LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_12 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LC_0LE0LD_0LF1LB_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1RC_0RE0RD_0RF1RB_1LF0LB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_13 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LC_0LE0LD_0LF1RA_1RF0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1RC_0RE0RD_0RF1LA_1LF0LB_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LC_0LE0LD_0LF1RA_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1RC_0RE0RD_0RF1LA_1LF0LB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1778_15 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RA_---0LE_0RA0LF_1LB0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LA_---0RE_0LA0RF_1RB0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_16 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RA_1LF0LE_0LF0LD_0RC0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LA_1RF0RE_0RF0RD_0LC0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_17 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1RB_1LE0LF_0RA0LD_0LE0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1LB_1RE0RF_0LA0RD_0RE0LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1778_18 : ~halts (TM_from_str "1RB1RF_0LB0LC_1LD1LC_1RE0LA_---0RF_0RG1RE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0RC_1RD1RC_1LE0RA_---0LF_0LG1LE_1LC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_19 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD---_1LE0LE_1RA0LD_1LF0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD---_1RE0RE_1LA0RD_1RF0LG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_20 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD---_1LE0LE_1RA0LD_1LF0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD---_1RE0RE_1LA0RD_1RF0LG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_21 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD---_1LE0LE_1RA0LD_1LF0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD---_1RE0RE_1LA0RD_1RF0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_22 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1LG_1LE---_1LF0LD_1LA0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD1RG_1RE---_1RF0RD_1RA0LG_0LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_23 : ~halts (TM_from_str "1RB1RF_0LB0RC_1RD0LF_1RE0RC_1LF1RG_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1LD0RF_1LE0LC_1RF1LG_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1778_24 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD1RE_1RE1LF_0RA1RC_1RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1RD1LE_1LE1RF_0LA1LC_1LG0RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
