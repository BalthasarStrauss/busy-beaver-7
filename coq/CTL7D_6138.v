(* CTL7D_6138.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6138) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_00 : ~halts (TM_from_str "1RB0RA_0RC0RB_1RD0LD_1LD0LE_1LF0LA_1RC1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LB_1LD0RD_1RD0RE_1RF0RA_1LC1RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE1LE_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LA0RD_1RE1RE_1LB0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6138_02 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_0LE---_0LC1RG_1RF0RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RF0RD_0RE---_0RC1LG_1LF0LA_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE1LG_1LF0LC_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_1RE1RG_1RF0RC_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6138_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0LE---_0LC0RC_1RF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_0RE---_0RC0LC_1LF0LA_1RA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_05 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0LF_0RE0RD_1RF0LF_1LF0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_0LD0RF_0LE0LD_1LF0RF_1RF0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6138_06 : ~halts (TM_from_str "1RB0RB_0RC0RB_0RD1LG_1LE0RF_0LE1RF_1RC---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_0LD1RG_1RE0LF_0RE1LF_1LC---_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_07 : ~halts (TM_from_str "1RB0RB_0RC1LD_0RD---_0RE1LA_1LF0RG_0LF1RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_0LD---_0LE1RA_1RF0LG_0RF1LA_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LG1LD_1RA---_0RF1RE_0RG0LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RG1RD_1LA---_0LF1LE_0LG0RG_0RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_09 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_10 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LG1LD_0LE---_1LF0RA_0RA0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RG1RD_0RE---_1RF0LA_0LA0RC_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0RA---_1LF1RE_1LB1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0LA---_1RF1LE_1RB1RG_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_12 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RD_0RE0RB_0RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LD_0LE0LB_0LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_13 : ~halts (TM_from_str "1RB0RD_0LC1RA_0RF0LD_1LA0RE_1RF---_1LG0LF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_0LF0RD_1RA0LE_1LF---_1RG0RF_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_14 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1RG_0RB0RF_0RD0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1LG_0LB0LF_0LD0RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_15 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LC0LA_1RE1LD_1RF1RB_0LD1RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_16 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RA0RF_0LB1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_1LA0LF_0RB1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6138_17 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LA1LD_0RE1LB_1LF1RF_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_0RA1RD_0LE1RB_1RF1LF_0RF1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_18 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_19 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD0RE_1LB0RC_1LF1LG_1RA1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD0LE_1RB0LC_1RF1RG_1LA1RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_20 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD0LD_0LE1RG_0RF0RE_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD0RD_0RE1LG_0LF0LE_1LA0RB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_21 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE1LD_0LC0LB_0RF1LG_0RA1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE1RD_0RC0RB_0LF1RG_0LA1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_22 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RB_---1LA_1RB1LF_0RB0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0LB_---1RA_1LB1RF_0LB0RG_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6138_23 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RG_1LE0LD_0RF1LD_---0RB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1LD1LG_1RE0RD_0LF1RD_---0LB_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6138_24 : ~halts (TM_from_str "1RB0RF_0RC0RB_1RD0LD_1LD1LE_1RC1RA_1LA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_1LD0RD_1RD1RE_1LC1LA_1RA1LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
