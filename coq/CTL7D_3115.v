(* CTL7D_3115.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3115) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_00 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RB_1LE1RA_1LG1LF_1LB0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD0LB_1RE1LA_1RG1RF_1RB0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD---_0RE0RD_1LF1RF_0LF0LA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD---_0LE0LD_1RF1LF_0RF0RA_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RE_1LG0LE_0RD0RF_0LA---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LE_1RG0RE_0LD0LF_0RA---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB---_0LE0LD_1RF0LB_0RA1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB---_0RE0RD_1LF0RB_0LA1LG_0LE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RD_0RF1LE_0RF0LB_1LF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LD_0LF1RE_0LF0RB_1RF0RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_05 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0RD_1RF1LE_1RF0LB_---0RA_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD0LD_1LF1RE_1LF0RB_---0LA_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LA_1LE1RB_1LF0LF_1LC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1RA_1RE1LB_1RF0RF_1RC0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_07 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_0RB0RE_0LE1LA_1LE0RG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD---_0LB0LE_0RE1RA_1RE0LG_1LD1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3115_08 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD0LE_1RE0RA_1LF0RF_1RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD0RE_1LE0LA_1RF0LF_1LA1RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_09 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_1LE0LD_1RF0RB_0LA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LE_1RE0RD_1LF0LB_0RA1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_10 : ~halts (TM_from_str "1RB0RA_0LB1RC_0RD0LD_1LE0LF_1LC---_1RA0LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_0LD0RD_1RE0RF_1RC---_1LA0RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_11 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LC---_1RA1LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RC---_1LA1RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3115_12 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_0LE0LB_1RA1LF_1LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_0RE0RB_1LA1RF_1RD1RG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LF_1RE1RA_0LF1RG_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD0RF_1LE1LA_0RF1LG_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3115_14 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RD1LB_0RF1RE_1RC1RA_0LB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1LD1RB_0LF1LE_1LC1LA_0RB1LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LG_0LF0LB_1RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RG_0RF0RB_1LA0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_0LC1RG_1LG0LB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_0RC1LG_1RG0RB_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_17 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LC_0LE0LA_1LA1RF_1RG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RD0RC_0RE0RA_1RA1LF_1LG---_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_18 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1LB_1RA0LB_1LG0RF_---0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0RD1RB_1LA0RB_1RG0LF_---0LD_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_19 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RD1LB_1RA1RD_0LG1LF_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LD1RB_1LA1LD_0RG1RF_0RA0RE_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_20 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RB1LD_0LB1LG_1RF0RF_1LA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_0LB1RD_0RB1RG_1LF0LF_1RA0LC_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3115_21 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0LC_1RE0LC_0RA1RF_1RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0RC_1LE0RC_0LA1LF_1LG---_0RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_22 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RB_1LB1RG_0LD1LF_0LF0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD1LB_1RB1LG_0RD1RF_0RF0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3115_23 : ~halts (TM_from_str "1RB0RA_1RC0RC_1RD0LE_1LC0RA_1LF0LB_0LB0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1LD0RE_1RC0LA_1RF0RB_0RB0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3115_24 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1RE0LC_1RA1RF_0RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RC_1LE0RC_1LA1LF_0LA0LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
