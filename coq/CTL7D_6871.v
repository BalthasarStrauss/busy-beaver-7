(* CTL7D_6871.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6871) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_00 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE0LA_1RF0LD_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE0RA_1LF0RD_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_01 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1RE_---1RB_1RB1RG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1LE_---1LB_1LB1LG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_02 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD0RD_1LE0LG_1RA1LC_---0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD0LD_1RE0RG_1LA1RC_---0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_03 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD0RD_1LE0LG_1RA1LF_1LB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD0LD_1RE0RG_1LA1RF_1RB0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_0RD1LA_0LA---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_0LD1RA_0RA---_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_05 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LD0RD_1LE0LG_1RA1LF_0RD0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0RD0LD_1RE0RG_1LA1RF_0LD0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_06 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LD0RD_1LE1LG_1RA1LC_1LC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0RD0LD_1RE1RG_1LA1RC_1RC0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6871_07 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1LE_0LC0RB_1LA1RD_1RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD1RE_0RC0LB_1RA1LD_1LD0RG_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_0RE0LF_1RC0LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_0LE0RF_1LC0RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_0RE1RF_1RC0LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_0LE1LF_1LC0RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD0RG_1LE1RE_1RA0LE_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD0LG_1RE1LE_1LA0RE_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6871_11 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RA_1LE1LG_0RA1RA_1LB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LA_1RE1RG_0LA1LA_1RB1RD_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_12 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD0RD_1LE0LG_1RA1LC_0LF0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD0LD_1RE0RG_1LA1RC_0RF0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6871_13 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0LF_0LE0RA_0RA0LC_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0RF_0RE0LA_0LA0RC_1LG0LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_14 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD1RG_1RE0RB_1LF---_0LB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD1LG_1LE0LB_1RF---_0RB1RF_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_15 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD0LE_1LE0RE_1LA0LA_---0LG_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD0RE_1RE0LE_1RA0RA_---0RG_1LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_16 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LG_0LD1LA_0RE0RC_1LG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RG_0RD1RA_0LE0LC_1RG0RA_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LG_0LD1LA_0RE0RC_1LG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RG_0RD1RA_0LE0LC_1RG0RF_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6871_18 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RB_1RE0LG_1LA0LE_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LB_1LE0RG_1RA0RE_0RE1LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6871_19 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD1LG_1RE---_0RE1RF_1LA0LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_0RD1RG_1LE---_0LE1LF_1RA0RB_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_20 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0LG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0RG_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_21 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RD1RE_0RF---_0LA0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LD1LE_0LF---_0RA0RD_1LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_22 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RC1RD_0RF1LB_1RC1LA_0LA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LC1LD_0LF1RB_1LC1RA_0RA0RG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6871_23 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LD_1RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_1RE1RD_1LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6871_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LB_1RE0LA_1LG1RB_1LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RB_1LE0RA_1RG1LB_1RE1LG_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
