(* CTL7D_4303.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4303) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_00 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD1LA_1LE0RF_1LB0LE_0LG---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD1RA_1RE0LF_1RB0RE_0RG---_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_01 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD1LA_1LE1RF_1LB0LE_1RG---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD1RA_1RE1LF_1RB0RE_1LG---_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_02 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD1LA_1LE1RF_1LB0LE_1RG---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD1RA_1RE1LF_1RB0RE_1LG---_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RE_1LA1LC_---0LD_1RG0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LE_1RA1RC_---0RD_1LG0LB_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RE_1LA1LC_---0LD_1RG0RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LE_1RA1RC_---0RD_1LG0LB_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RA_1LA0RE_1LB1LE_1RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LA_1RA0LE_1RB1RE_1LG0RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_06 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1LE0RB_1RF0LG_---0RD_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RD1RC_1RE0LB_1LF0RG_---0LD_0RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_07 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RA1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LA1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_08 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RB1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LB1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_09 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RC1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LC1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_10 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RF1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LF1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_11 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LG1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4303_12 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1RG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1LG1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_13 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD---_1LE1LG_1RF0LD_1LD1RA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_0RD---_1RE1RG_1LF0RD_1RD1LA_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_14 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_1LE0LD_0RG0LF_1LD0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LA_1RE0RD_0LG0RF_1RD0RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD1LD_1RE1LC_0RF1RE_0RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0RD1RD_1LE1RC_0LF1LE_0LG1LA_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4303_16 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1LD_1LB0RG_1LB1RF_0RE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1RD_1RB0LG_1RB1LF_0LE1LG_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_17 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LF1LD_0RE0LG_1LC1RA_0LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RF1RD_0LE0RG_1RC1LA_0RA0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LB1LF_1RA0LC_1LE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RB1RF_1LA0RC_1RE0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_19 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RA1LF_1LF0LC_1RG0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LA1RF_1RF0RC_1LG0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_20 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_0LE0RB_1RF0LB_0RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_0RE0LB_1LF0RB_0LG1LE_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF0LE_1RA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF0RE_1LA1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_22 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA1LC_1LB1RA_1LG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RB_1LA1RC_1RB1LA_1RG1RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA1LF_0LB0RB_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA1RF_0RB0LB_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4303_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0RF_0RD1RA_0RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0LF_0LD1LA_0LG1RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
