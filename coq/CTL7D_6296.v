(* CTL7D_6296.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6296) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_00 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RG_1LA1RF_0LD0RA_0LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LG_1RA1LF_0RD0LA_0RA1LF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6296_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC0RD_---0LE_1LA0RF_0RB0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC0LD_---0RE_1RA0LF_0LB0RG_1RG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RD_1RC1RG_0RE1LF_1RC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LD_1LC1LG_0LE1RF_1LC0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6296_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LA---_0RF0LA_0LG0RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LD_1RA---_0LF0RA_0RG0LA_1RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6296_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RD_1LA---_1LF0LA_0RG0LA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LD_1RA---_1RF0RA_0LG0RA_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD0LD_0RE0LC_1RA0LF_1RE1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LD0RD_0LE0RC_1LA0RF_1LE1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RB1LD_0RA---_0LF1LB_0RF1RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LB1RD_0LA---_0RF1RB_0LF1LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1RF1LE_1LF1LC_1LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1LF1RE_1RF1RC_1RG1LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_08 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD1RC_1LE1LF_1RD0LG_1LA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD1LC_1RE1RF_1LD0RG_1RA0RA_---0LB") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_09 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1LC_0LE0RG_1LF---_0LB0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1RC_0RE0LG_1RF---_0RB0LC_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LE0LD_0RA0RD_0LC1LF_0LG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RE0RD_0LA0LD_0RC1RF_0RG---_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1RE1LE_0LG0RA_0RD---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1LE1RE_0RG0LA_0LD---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6296_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RF_1LE---_1LA0LG_1LE0RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LF_1RE---_1RA0RG_1RE0LE_0RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD1RE_1LD1LE_1LA0RC_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD1LE_1RD1RE_1RA0LC_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RC_1LE1LA_0LG1LD_0RF1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LC_1RE1RA_0RG1RD_0LF1LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_15 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RD_0LE1LG_---0LF_1RC1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LD_0RE1RG_---0RF_1LC1RF_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_0LC0LF_1RB0RD_0RE0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_0RC0RF_1LB0LD_0LE0RA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_17 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RE0LE_0RF0LD_1RB---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LF_0LE0RE_0LF0RD_1LB---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE1LE_1RB0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LA0RD_1RE1RE_1LB0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_19 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_0RE0LD_1RA1LG_---0LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_0LE0RD_1LA1RG_---0RA_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6296_20 : ~halts (TM_from_str "1RB0RB_1RC1LB_1RD1LG_1LE0LD_0LF1LD_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1LD1RG_1RE0RD_0RF1RD_0LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6296_21 : ~halts (TM_from_str "1RB0RC_0RC1LD_0RD0LG_0RE1LA_1LF1RC_0LF1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_0LD0RG_0LE1RA_1RF1LC_0RF1LE_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_23 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LA1LC_1RB1RE_---1RF_0RA0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1RA1RC_1LB1LE_---1LF_0LA0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6296_24 : ~halts (TM_from_str "1RB0RD_0RC1LA_0RD---_0RE0LB_1RF0LF_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_0LD---_0LE0RB_1LF0RF_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
