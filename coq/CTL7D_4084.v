(* CTL7D_4084.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4084) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1RE0LF_0RC1RG_1LD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA0RD_1LE0RF_0LC1LG_1RD0RD_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_02 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RF0LD_1LE1RB_1LB0LG_0LC1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1LF0RD_1RE1LB_1RB0RG_0RC1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LC1LG_1RF0RC_0RC1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RE0RD_1RC1RG_1LF0LC_0LC1RA_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG1LD_1LE---_0LF0LC_0RA0LA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RG1RD_1RE---_0RF0RC_0LA0RA_1LF1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LC0LC_1LF0RC_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RC0RC_1RF0LC_1LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4084_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1RF_1LG1LE_1LB0LA_1RD0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1LF_1RG1RE_1RB0RA_1LD0LB_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_07 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LC_0LE0LC_0RF1RG_1RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD0RC_0RE0RC_0LF1LG_1LA1LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_08 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD---_1RE1RA_1LF0LG_1RD0LE_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD---_1LE1LA_1RF0RG_1LD0RE_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_09 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4084_10 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RE_0LF0LA_1RC0RC_0LG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD1LE_0RF0RA_1LC0LC_0RG0RB_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4084_11 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD1RA_0RA0LA_1LF0RG_0LB0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD1LA_0LA0RA_1RF0LG_0RB0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_12 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_13 : ~halts (TM_from_str "1RB0RB_0LC0LA_1LD1LC_1RE1LB_0LD1RF_1RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RA_1RD1RC_1LE1RB_0RD1LF_1LG1LE_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_14 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RA1LD_1LB1LC_0RD0LF_0LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_1LA1RD_1RB1RC_0LD0RF_0RG1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_15 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0LF_1LE0LC_1RA0LD_1RG---_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0RF_1RE0RC_1LA0RD_1LG---_0LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LD_0RE0LG_1LF0LB_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RD_0LE0RG_1RF0RB_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_17 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD0LF_1RE1LD_0LA0RD_---1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1RD0RF_1LE1RD_0RA0LD_---1RG_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_18 : ~halts (TM_from_str "1RB0RB_1LC---_0LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_19 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA0LD_1RE0LE_0RB1LF_0RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA0RD_1LE0RE_0LB1RF_0LG0RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4084_20 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RD0LB_0RE0RC_1RA0RA_1LC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1LD0RB_0LE0LC_1LA0LA_1RC1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_21 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG0LD_0LE1LC_1LF1LD_1RE---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG0RD_0RE1RC_1RF1RD_1LE---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_22 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LA1LB_1RF1LE_0LB0RG_---0RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RA1RB_1LF1RE_0RB0LG_---0LE_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LA0RD_1LA1LE_1LD0LF_1RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RA0LD_1RA1RE_1RD0RF_1LA0RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4084_24 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LA1LD_1RB0LG_1LF1LD_0RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RA1RD_1LB0RG_1RF1RD_0LA---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
