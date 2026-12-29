(* CTL7D_6764.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6764) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_00 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_0LD0LC_1LE0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_0RD0RC_1RE0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_01 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1RD1LE_1LB0LC_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1LD1RE_1RB0RC_1RC0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_02 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RA_0RE1RE_1RF1RD_1LG1LB_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LA_0LE1LE_1LF1LD_1RG1RB_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_03 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LF0RD_1LE1RC_1LC1LA_1RD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_1RF0LD_1RE1LC_1RC1RA_1LD0RG_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_04 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0RC_1LE0RB_1RF1LD_1LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0LC_1RE0LB_1LF1RD_1RG0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_05 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD0RG_0LE0RA_1LF0LF_0RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD0LG_0RE0LA_1RF0RF_0LC0RA_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD1RG_0RE0LE_1LE1LF_1RB0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD1LG_0LE0RE_1RE1RF_1LB0LC_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_07 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RG_0RF---_0RD0RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LG_0LF---_0LD0LG_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA---_0RE1RB_1RF0RF_0LG0RB_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA---_0LE1LB_1LF0LF_0RG0LB_1RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_1RD0RA_1LE1RC_0LB1LF_0LG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1LD0LA_1RE1LC_0RB1RF_0RG1LA_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1LA_1LD1RE_1LC1RC_---1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1RA_1RD1LE_1RC1LC_---1LG_1RD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RF1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LF1RA_0LF1LG_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_12 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE0LC_0RE1RF_1LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE0RC_0LE1LF_1RC0LG_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_13 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE1LG_0RE1RF_1LD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE1RG_0LE1LF_1RD0RB_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_14 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LD1LA_0RD0LE_1RF---_0RF1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1RD1RA_0LD0RE_1LF---_0LF1LG_1RC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6764_15 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RF0RD_1LE1RG_0LF1RD_1LA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0LC_1LF0LD_1RE1LG_0RF1LD_1RA1RE_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_16 : ~halts (TM_from_str "1RB0LA_1LB1LC_1RD0LF_1LA1RE_1LE0RD_---1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1RC_1LD0RF_1RA1LE_1RE0LD_---1RG_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_17 : ~halts (TM_from_str "1RB0LA_1LC---_1RD0LD_0LB1RE_0RE0RF_1LG0LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1LD0RD_0RB1LE_0LE0LF_1RG0RB_0RG1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_18 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RD0LB_1RA1RE_1RF0RG_0RE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_0LD0RB_1LA1LE_1LF0LG_0LE0RE_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_19 : ~halts (TM_from_str "1RB0LA_1LC0LD_---0LD_0LE1LA_1RF0LB_0RF1RG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_---0RD_0RE1RA_1LF0RB_0LF1LG_1RD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_20 : ~halts (TM_from_str "1RB0LA_1LC0LD_---0LD_0LE1LA_1RF0LC_0RF1RG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_---0RD_0RE1RA_1LF0RC_0LF1LG_1RD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_21 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LE0LD_0LC1LA_1RF---_0RF1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0RE0RD_0RC1RA_1LF---_0LF1LG_1RD0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_22 : ~halts (TM_from_str "1RB0LA_1LC0LD_0RF0LD_0LE1LA_1RC---_0RF1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0LF0RD_0RE1RA_1LC---_0LF1LG_1RD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6764_23 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA1LD_1RE0RG_0LC0RF_0RF0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA1RD_1LE0LG_0RC0LF_0LF0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6764_24 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_0RE1LA_0LF0LE_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_0LE1RA_0RF0RE_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
