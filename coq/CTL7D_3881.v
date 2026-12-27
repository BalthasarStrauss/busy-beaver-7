(* CTL7D_3881.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3881) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_00 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RD_1LE0LA_1LA1LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LD_1RE0RA_1RA1RF_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_01 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1RC0LA_1RG1RF_1RE0RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1LC0RA_1LG1LF_1LE0LD_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_02 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LE0RA_0RE---_0RF0LB_1RC1RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RE0LA_0LE---_0LF0RB_1LC1LG_1LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_03 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LD0LB_1RE0LG_1LA1RF_1LE0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_0RD0RB_1LE0RG_1RA1LF_1RE0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3881_04 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LE0RA_1LB---_1LF0LD_1RG1RB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1RE0LA_1RB---_1RF0RD_1LG1LB_1RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_05 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_0LE1LA_0RC0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_0RE1RA_0LC0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_06 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_1RE1LA_1RB1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_1LE1RA_1LB1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_07 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RE1RA_1LB0LD_1RB1RF_0RC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LE1LA_1RB0RD_1LB1LF_0LC1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_08 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RA0LC_1RE1LA_1RG1LF_0RD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LA0RC_1LE1RA_1LG1RF_0LD1LF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_09 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RD0RB_0RF1LE_1LG0LC_1LG1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LD0LB_0LF1RE_1RG0RC_1RG1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_10 : ~halts (TM_from_str "1RB1LD_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RG_0LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_11 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LD0LC_0LE0RG_1RE0RF_1LA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0RD0RC_0RE0LG_1LE0LF_1RA---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3881_12 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LD1LC_1RE0LF_0LB0RA_1LE0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1RD1RC_1LE0RF_0RB0LA_1RE0RA_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_---1LD_1LE1LG_1RF0LE_1RF0RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_---1RD_1RE1RG_1LF0RE_1LF0LB_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3881_14 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LE1RA_---0RB_1RB0LF_0LG0LD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1RE1LA_---0LB_1LB0RF_0RG0RD_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3881_15 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_1RE1RB_0RA1RF_0RE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_1LE1LB_0LA1LF_0LE1LG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_16 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LE0RB_1RC0RG_1RG0LF_---0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RE0LB_1LC0LG_1LG0RF_---0LB_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_17 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_1RG1RB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_1LG1LB_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0RD_1LB1RD_1RF1LF_1RG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LA0LD_1RB1LD_1LF1RF_1LG0RF_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_19 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_1LE0LE_1RF0LA_0RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LA1RC_1RE0RE_1LF0RA_0LG0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_20 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE0RD_1LA0LE_1LA1LA_0RC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LE0LD_1RA0RE_1RA1RA_0LC1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3881_21 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LF0RD_1RB1LE_0LC0LA_1LD---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1RF0LD_1LB1RE_0RC0RA_1RD---_1RA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_22 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RG_1RC1LE_1LF0LE_1LD0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LG_1LC1RE_1RF0RE_1RD0RA_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_23 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LF_1LE0RE_1RA1LC_0LG0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RF_1RE0LE_1LA1RC_0RG0RC_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3881_24 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA1RE_1RF1LB_---1RF_1LA0RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA1LE_1LF1RB_---1LF_1RA0LG_0LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
