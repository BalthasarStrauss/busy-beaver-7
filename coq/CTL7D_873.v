(* CTL7D_873.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 873) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_00 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD1RG_1LE0LB_0LA---_1RA1LD_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD1LG_1RE0RB_0RA---_1LA1RD_1LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_01 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD1RG_1LE0LB_0LA0RG_---1LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD1LG_1RE0RB_0RA0LG_---1RD_1RF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_02 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD1RG_1LE1LB_0LA0LB_---1LE_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD1LG_1RE1RB_0RA0RB_---1RE_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_03 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RE_---1RE_0LG0LA_1RD1LF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LE_---1LE_0RG0RA_1LD1RF_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_04 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD1RF_1RD0LE_1LB1LF_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD1LF_1LD0RE_1RB1RF_0LG1RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_05 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RD_1LE0RG_1RG0LA_---1RD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD0LD_1RE0LG_1LG0RA_---1LD_1LF1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_06 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RB_1LE0RG_0LF0RF_1LB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1LB_1RE0LG_0RF0LF_1RB1RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_07 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RB_1LE0RG_0LF1LE_1LB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1LB_1RE0LG_0RF1RE_1RB1RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_08 : ~halts (TM_from_str "1RB1LA_1RC0LG_0LC0RD_1LE0RF_1RF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_0RC0LD_1RE0LF_1LF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_09 : ~halts (TM_from_str "1RB1LA_1RC0LG_0RD0LD_1RE0LA_1LF0RG_---1LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_0LD0RD_1LE0RA_1RF0LG_---1RE_1RD0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_10 : ~halts (TM_from_str "1RB1LA_1RC0LG_0RD0RE_1LE---_0LF1RE_0RG0LA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_0LD0LE_1RE---_0RF1LE_0LG0RA_1RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_11 : ~halts (TM_from_str "1RB1LA_1RC0LG_1LD0LC_1RE0LC_0RA1RF_1RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1RD0RC_1LE0RC_0LA1LF_1LG---_0RE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_12 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0RD_0LE0RA_0LD1RF_0LA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0LD_0RE0LA_0RD1LF_0RA0RB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_13 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RE_1RE0LA_0RF0RC_1LF0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1LE_1LE0RA_0LF0LC_1RF0RB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_14 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RF_1RE---_0RF0LA_1LG1RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1LF_1LE---_0LF0RA_1RG1LB_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_15 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0LC_1RF1RE_1LC1RG_0RD1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD0RC_1LF1LE_1RC1LG_0LD1LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_873_16 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD1RE_1LA1LE_0LG0LF_1LD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD1LE_1RA1RE_0RG0RF_1RD0RA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_17 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD---_0LF0LE_1RG0LD_1RE1LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD---_0RF0RE_1LG0RD_1LE1RF_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_18 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0LB_---1LE_1LF0LE_1LG1RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0RB_---1RE_1RF0RE_1RG1LG_1RA0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_19 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0LB_---1LE_1LF0LE_1LG1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0RB_---1RE_1RF0RE_1RG1LG_1LA0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_20 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0LC_1LA0LE_1LC1RF_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0RC_1RA0RE_1RC1LF_0LG---_0RC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_21 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0LC_1RA0LE_1LC1RF_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0RC_1LA0RE_1RC1LF_0LG---_0RC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_22 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0RF_---1LE_0LG0LF_1LE0LF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0LF_---1RE_0RG0RF_1RE0RF_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_23 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1LA0LF_0LG1LD_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---0RE_1RA0RF_0RG1RD_0LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_873_24 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---1LE_1RF0LE_0LD0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---1RE_1LF0RE_0RD0LG_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
