(* CTL7D_2773.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2773) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2773_01 : ~halts (TM_from_str "1RB0LA_1LC1LA_0RE0LD_0RB1LF_0RG1RC_0LB---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_0LE0RD_0LB1RF_0LG1LC_0RB---_1LB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_02 : ~halts (TM_from_str "1RB0LA_1LC1LG_0RD0LB_1RG0RE_1RF---_1LB1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_0LD0RB_1LG0LE_1LF---_1RB1LD_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2773_03 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_1LE1RG_1RF0RE_0RB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_1RE1LG_1LF0LE_0LB1LD_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1LE0RC_1RF1RG_1RA1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1RE0LC_1LF1LG_1LA1RC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB0LG_0RA0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB0RG_0LA0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_06 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_07 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_08 : ~halts (TM_from_str "1RB0LA_1RC0LD_1RD0RG_1LE1RA_0LF0LE_1LB1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1LD0LG_1RE1LA_0RF0RE_1RB1LF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_09 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RF_1LB0RG_0LD1LA_1RC1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LF_1RB0LG_0RD1RA_1LC1LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RB0LE_1RF1LE_0RG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_1LB0RE_1LF1RE_0LG1RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0RE_0LC1LF_0LD---_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0LE_0RC1RF_0RD---_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_12 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1RF_0LE1RC_1RA1LE_1LB1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1LF_0RE1LC_1LA1RE_1RB1RD_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_13 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD1RE_1RE0RG_1LF0LB_1RA1LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD1LE_1LE0LG_1RF0RB_1LA1RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2773_14 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_0RG0RE_---1RF_0LB1RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_0LG0LE_---1LF_0RB1LA_0RA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_15 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RF_0LE0RF_1RA1LE_1RE1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LF_0RE0LF_1LA1RE_1LE1RB_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_16 : ~halts (TM_from_str "1RB0LB_0LC0LF_---1LD_1LE1LA_1RB1RC_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_---1RD_1RE1RA_1LB1LC_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_17 : ~halts (TM_from_str "1RB0LB_0LC0RA_1RD1LB_1LE---_0LE1RF_1LA0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LA_1LD1RB_1RE---_0RE1LF_1RA0LG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_18 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LE1LD_1LB1LF_1RF0RG_0RA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0RE1RD_1RB1RF_1LF0LG_0LA---_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_19 : ~halts (TM_from_str "1RB0LB_0LC1LA_0RD1LB_1RE---_0RF0LB_1RG1RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_0LD1RB_1LE---_0LF0RB_1LG1LE_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_20 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1LA_1RE---_0RF0RD_1LG1RB_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1RA_1LE---_0LF0LD_1RG1LB_0RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_21 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD0RA_1LE0RC_1LB1LD_0LG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD0LA_1RE0LC_1RB1RD_0RG---_0RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_22 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0LE_0LA0LG_1LE1LF_1LG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0RE_0RA0RG_1RE1RF_1RG---_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_23 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0LE_0LA1RB_1LE1LF_1LG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0RE_0RA1LB_1RE1RF_1RG---_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2773_24 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA0LC_1RE0RF_0RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA0RC_1LE0LF_0LD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
