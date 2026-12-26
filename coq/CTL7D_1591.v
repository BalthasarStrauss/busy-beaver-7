(* CTL7D_1591.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1591) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_00 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_1LC0RG_1LF0RE_0LF0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_1RC0LG_1RF0LE_0RF0RA_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_01 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LB1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RB1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_02 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LC1LA_1RA0LD_1LB1LF_---0LG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RC1RA_1LA0RD_1RB1RF_---0RG_0LE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_03 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD0LB_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD0RB_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_04 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_05 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1RF_0LA0RC_1LF---_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD1LF_0RA0LC_1RF---_1LG0RG_1LA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_06 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD0LD_1LC0LE_0LG0RF_1RA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD0RD_1RC0RE_0RG0LF_1LA---_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_07 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD0LD_1LC0LE_1LG0RF_1RA---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD0RD_1RC0RE_1RG0LF_1LA---_0LC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_08 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD---_1LE1LF_0RA0LF_1LG0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD---_1RE1RF_0LA0RF_1RG0RA_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_09 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD---_1LE1LF_0RA0LF_1LG0LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD---_1RE1RF_0LA0RF_1RG0RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_10 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD0RG_1LE1LF_0RA0LF_1LC0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD0LG_1RE1RF_0LA0RF_1RC0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD1RD_1LE---_0RA0LF_1RG1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD1LD_1RE---_0LA0RF_1LG1RG_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_12 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD1RG_1LE0LA_0LD1LF_1RD1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0LD1LG_1RE0RA_0RD1RF_1LD1RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_13 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD1RB_1LA0RG_1LF0LA_0RF1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1LD1LB_1RA0LG_1RF0RA_0LF1RD_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_14 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD1RB_1LA0RG_1LF0LA_1LA1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1LD1LB_1RA0LG_1RF0RA_1RA1RD_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_15 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0LE_1LA1LD_0RC0LC_0RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD0RE_1RA1RD_0LC0RC_0LG0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_16 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0LE_1LA1LD_0RC0LC_1RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD0RE_1RA1RD_0LC0RC_1LG0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1591_17 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0LG_0LE---_1RA0LC_1LE0RA_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD0RG_0RE---_1LA0RC_1RE0LA_0RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_18 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RA_0LA1LF_0LD---_0LG0LD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD1LA_0RA1RF_0RD---_0RG0RD_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_19 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE0LG_1RE1LC_0LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD1LB_0RE0RG_1LE1RC_0RB1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_20 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE0LG_1RE1LC_1LD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD1LB_0RE0RG_1LE1RC_1RD1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_21 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD1RG_1LA0LD_0LD1LE_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1LD1LG_1RA0RD_0RD1RE_1LA0RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_22 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RA0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_23 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RA0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1591_24 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RB0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
