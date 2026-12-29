(* CTL7D_6633.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6633) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_00 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RE_1LA0LB_1RF---_1RB1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LE_1RA0RB_1LF---_1LB1LG_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_01 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG1RD_0RA0LE_---1LF_1LC0LB_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG1LD_0LA0RE_---1RF_1RC0RB_1RG1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LB_0RA1LB_0RF0RG_1RC0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RB_0LA1RB_0LF0LG_1LC0LC_---1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6633_03 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LD1RA_1LF1LE_1LB0LB_0RC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0RD1LA_1RF1RE_1RB0RB_0LC0RG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_04 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD1RE_1LD1RC_0RA0LF_---1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD1LE_1RD1LC_0LA0RF_---1RG_1RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_05 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LE0LD_1LC1RG_0RF0LD_1RD---_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_0RE0RD_1RC1LG_0LF0RD_1LD---_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_06 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE---_0LB1RB_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE---_0RB1LB_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_07 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD1RA_1RE0LF_0RB---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD1LA_1LE0RF_0LB---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LF0LD_1RA1LB_1LD0RD_1RG---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RF0RD_1LA1RB_1RD0LD_1LG---_1RD1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_09 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RD1RA_1RE0LF_1LF---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LD1LA_1LE0RF_1RF---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_10 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RE_0LE0LC_0RB0LG_1LD---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LE_0RE0RC_0LB0RG_1RD---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_11 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RF1LD_0LE1RE_0RC0LF_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LF1RD_0RE1LE_0LC0RF_1RE1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_12 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE0LA_1LB0LF_1LG---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD0LA_0RE0RA_1RB0RF_1RG---_0RD1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_13 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RF_1LE0LA_0LF---_1RG0LB_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LF_1RE0RA_0RF---_1LG0RB_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_14 : ~halts (TM_from_str "1RB0RE_0RC1RG_0RD1RB_1LE0LA_0LF0LD_1LA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0LD1LB_1RE0RA_0RF0RD_1RA0RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_15 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RA1LD_1RD1RF_0RE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LA1RD_1LD1LF_0LE1LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_16 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0LC_1RA0LC_0RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0RC_1LA0RC_0LA1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_17 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RD1LC_1RA1LE_0LC0LD_1RD0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_0LD1RC_1LA1RE_0RC0RD_1LD0LG_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6633_18 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RA1LD_0LC1LD_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LA1RD_0RC1RD_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6633_19 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE0LD_1RA1LG_1RE1LF_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RE0RD_1LA1RG_1LE1RF_1LF0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_20 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RG_0LB0LD_1RD1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LG_0RB0RD_1LD1LE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_21 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0RB_1LE1RG_0LB1RG_1RD---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0LB_1RE1LG_0RB1LG_1LD---_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_22 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE0LD_1LE---_0RF1RG_0LB1RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RE0RD_1RE---_0LF1LG_0RB1LE_0LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6633_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG1LD_1LA0LE_0LB1RA_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RG1RD_1RA0RE_0RB1LA_1LB1LF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6633_24 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1RD_0LE0RC_0RF0LD_0LG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1LD_0RE0LC_0LF0RD_0RG1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
