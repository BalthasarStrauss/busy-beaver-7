(* CTL7D_6966.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6966) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6966_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_1LA0LA_---0RB_0RG1LA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1LF_1RA0RA_---0LB_0LG1RA_0RB0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RF1RD_1LG1LE_---0RF_1LD1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LF1LD_1RG1RE_---0LF_1RD1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RE_0LA1LD_1LA1RE_1RE0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1LD0LE_0RA1RD_1RA1LE_1LE0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD1RG_1RE1LF_1RF---_1LA1LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD1LG_1LE1RF_1LF---_1RA1RB_1RC0LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6966_04 : ~halts (TM_from_str "1RB0LE_0LC1LE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_0LA---_1RA0LA_0RG0RE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_0RA---_1LA0RA_0LG0LE_1LD1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6966_06 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0LA_1RE0RD_1LF0LG_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0LD0RA_1LE0LD_1RF0RG_1RA0RE_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_07 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RF_1RE0RG_0LB0LA_1LA---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LF_1LE0LG_0RB0RA_1RA---_0LE0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6966_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1LE_1LC0RD_---0LF_1LG0RF_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1RE_1RC0LD_---0RF_1RG0LF_1RD1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_09 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1RB_1LE1RC_0LF1LA_0LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1LB_1RE1LC_0RF1RA_0RG0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6966_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RC_1RE0RD_1LF0LG_1LA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LC_1LE0LD_1RF0RG_1RA0RE_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LC_1LE1RA_1LC1LC_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0RC_1RE1LA_1RC1RC_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RA_1LF0LA_0RC0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LA_1RF0RA_0LC0LE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_14 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE0LA_1RF0LD_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE0RA_1LF0RD_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_15 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LD0RD_1LE0LG_1RA1LF_1LB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0RD0LD_1RE0RG_1LA1RF_1RB0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6966_16 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0LG_1RE0LG_1LA0LE_0LE1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD0RG_1LE0RG_1RA0RE_0RE1LD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_17 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_1LD0RF_0LA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_1RD0LF_0RA0LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6966_18 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LG0LE_0RF---_0RC0LB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RG0RE_0LF---_0LC0RB_1RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_19 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD1RC_1RE0RC_1RF1LB_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD1LC_1LE0LC_1LF1RB_1RA1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_20 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD0LA_1LF0RE_1LC0RD_1RE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_0RD0RA_1RF0LE_1RC0LD_1LE0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_21 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0LE---_0RG1RF_0RF1RE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0RE---_0LG1LF_0LF1LE_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6966_22 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1RC_0LA0RE_0LB1RF_1LE0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD1LC_0RA0LE_0RB1LF_1RE0LG_1RD0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_23 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_1LB0LC_0RF1RD_0RE---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_1RB0RC_0LF1LD_0LE---_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6966_24 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE1LA_0LF1RE_0RB1LF_0LC---_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE1RA_0RF1LE_0LB1RF_0RC---_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
