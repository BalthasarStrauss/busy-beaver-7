(* CTL7D_1593.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1593) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_00 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LB1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1RB1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_01 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_02 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD1RG_0LB1LG_---0LF_1LB1LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1LD1LG_0RB1RG_---0RF_1RB1RF_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_03 : ~halts (TM_from_str "1RB1RE_0RC1LB_0LD0LF_1LE0RG_1RA1RC_1LD1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_0RD0RF_1RE0LG_1LA1LC_1RD1RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_04 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LB1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1RB1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_05 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD0LB_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD0RB_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_06 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_07 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_08 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LB1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RB1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_09 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1LF_1RA1LG_1LB0RD_0RE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1RF_1LA1RG_1RB0LD_0LE0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_10 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1LF_1RA1LG_1LB0RD_1RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1RF_1LA1RG_1RB0LD_1LA0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1593_11 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_12 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA0RG_0LF0LA_1LF0LF_---0LB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA0LG_0RF0RA_1RF0RF_---0RB_1LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_13 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1LG_1LB1LE_1RF0LB_---0RD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1RG_1RB1RE_1LF0RB_---0LD_0LG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_14 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RA_1LB1LE_0RF0LB_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1LA_1RB1RE_0LF0RB_1LG1RF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_15 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LC1RD_1LB1RB_1RF0LE_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RC1LD_1RB1LB_1LF0RE_0LB1LG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_16 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RF_1RA0LC_1LD0LG_1RB---_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD0LF_1LA0RC_1RD0RG_1LB---_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_17 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1LC_0RA0LG_1RF0RA_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD1RC_0LA0RG_1LF0LA_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_18 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1LC_1RB0LG_1RF0RA_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD1RC_1LB0RG_1LF0LA_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_19 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_1RB0LF_1RG0LD_1RD1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD1LA_1LB0RF_1LG0RD_1LD1LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_20 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_1LA0LB_0LD1LE_0LG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_1RA0RB_0RD1RE_0RG0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_21 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RC_1RA0LA_1LB0LE_1LG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LC_1LA0RA_1RB0RE_1RG0RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_22 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD0LG_0LA0RD_1LB---_1LC0LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1LD0RG_0RA0LD_1RB---_1RC0RE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_23 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0RB_1LA---_0LE0LF_0RD1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0LB_1RA---_0RE0RF_0LD1RC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1593_24 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0RB_1LA---_1RB0LF_0RD1LC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0LB_1RA---_1LB0RF_0LD1RC_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
