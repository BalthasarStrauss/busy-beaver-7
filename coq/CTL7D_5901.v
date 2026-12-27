(* CTL7D_5901.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5901) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RB0LD_1RC1LE_1LF0LC_1LA0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0LB0RD_1LC1RE_1RF0RC_1RA0LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_01 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD---_1RF1RE_1LA0RD_1LF1LE_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD---_1LF1LE_1RA0LD_1RF1RE_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_02 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RE_1LA1LC_0RB0LC_1RE0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LE_1RA1RC_0LB0RC_1LE0LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_03 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LC0RD_0RF0RE_1LA0RC_1RE---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RC0LD_0LF0LE_1RA0LC_1LE---_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_04 : ~halts (TM_from_str "1RB1RA_0LC0RA_0RE1LD_1LE0LG_1RF0LB_0RF0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0LE1RD_1RE0RG_1LF0RB_0LF0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_05 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1LF_0LE1LE_0LD1RA_1LG---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1RF_0RE1RE_0RD1LA_1RG---_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_06 : ~halts (TM_from_str "1RB1RA_1LC0LC_1LD1RD_1LE0RC_---1LF_1LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1RD1LD_1RE0LC_---1RF_1RG0LC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_07 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RD0RC_1LE0LA_1LG1RF_---1LB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LD0LC_1RE0RA_1RG1LF_---1RB_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_08 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LF1LD_0RA0RB_0LC0RB_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RF1RD_0LA0LB_0RC0LB_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_09 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LD_1RF0LB_0LG1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RD_1LF0RB_0RG1LG_0LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_0LG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RF_0RC0RE_0RG---_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RA---_0LC0LF_1LG0RA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_0LA---_0RC0RF_1RG0LA_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_12 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG0LD_0RE0RF_0RA---_1LC0LB_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG0RD_0LE0LF_0LA---_1RC0RB_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_0RE1LE_1LF0LB_1RG0LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---0RD_0LE1RE_1RF0RB_1LG0RF_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_14 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF1LD_1RA1LE_---1LF_0LC1RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RF1RD_1LA1RE_---1RF_0RC1LG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_15 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LG0LD_1RE1LF_0RA---_1LA0LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_0RG0RD_1LE1RF_0LA---_1RA0RC_1RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1RA1LF_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1LA1RF_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA0LD_1RA1LG_1LF0RE_1LB---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA0RD_1LA1RG_1RF0LE_1RB---_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_1LF0LG_0RG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_1RF0RG_0LG1LG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_19 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LF0LD_1RE0LC_1LE0LF_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RF0RD_1LE0RC_1RE0RF_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_20 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RE1LF_1LB1LE_1LD0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LE1RF_1RB1RE_1RD0RC_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5901_21 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LE0LD_0RB0LC_0RF0RB_---1RB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RE0RD_0LB0RC_0LF0LB_---1LB_0RE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_22 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LE0LD_0LC0RF_1RF1LD_1RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_0RE0RD_0RC0LF_1LF1RD_1LG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_23 : ~halts (TM_from_str "1RB1RA_1LC1RE_---1LD_0RA1LE_1LA0RF_0LG1LF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_---1RD_0LA1RE_1RA0LF_0RG1RF_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5901_24 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RF1LD_0RB0LC_0RG1RF_1LA0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LF1RD_0LB0RC_0LG1LF_1RA0LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
