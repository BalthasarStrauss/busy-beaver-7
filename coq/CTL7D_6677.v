(* CTL7D_6677.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6677) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_00 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA0LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA1RG_0RF0LE_1LA1RD_0LE0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0RA1LG_0LF0RE_1RA1LD_0RE0LD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RF1LA_1LE1RF_0LB1LG_1RD0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1LF1RA_1RE1LF_0RB1RG_1LD0LC_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LD_1RE0LA_0LF0RG_0LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RD_1LE0RA_0RF0LG_0RG1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_04 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0LD1LE_1RG0RF_0RA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0RD1RE_1LG0LF_0LA1RF_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD0LB_---0LE_1LF1RA_0RG1LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD0RB_---0RE_1RF1LA_0LG1RE_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_06 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD0LC_1LA0RG_0RD1LF_---0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1LD0RC_1RA0LG_0LD1RF_---0RG_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_1LE1RE_0LA0RD_1RB---_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_1RE1LE_0RA0LD_1LB---_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RD1LC_0LE1LB_0RA---_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_0LD1RC_0RE1RB_0LA---_0LG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_09 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD---_0LE1LD_0RA1RC_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0RD---_0RE1RD_0LA1LC_0LG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_0LE0RB_1RF1LA_1LG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_0RE0LB_1LF1RA_1RG0RC_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_1LA1RE_1RG0RA_0LD0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE1RD_1RA1LE_1LG0LA_0RD0RA_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_12 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0LF_1RD0RA_1LG0LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0RF_1LD0LA_1RG0RE_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_13 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE1RF_0LA0RB_0LB0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD0LG_1RE1LF_0RA0LB_0RB0LD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RA_1LE1RF_0LA0LC_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LA_1RE1LF_0RA0RC_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_15 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RG_1LE0RB_1LF0RC_0LA0LG_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LG_1RE0LB_1RF0LC_0RA0RG_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_16 : ~halts (TM_from_str "1RB0RA_0LC1RG_0RF0LD_1LE1RC_1RA0LC_0LD0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_0LF0RD_1RE1LC_1LA0RC_0RD0LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_17 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LB_0LE1LC_1LF1LD_1RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RB_0RE1RC_1RF1RD_1LA0RG_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_18 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RF_1LE0LB_1RB1RG_1RE---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LF_1RE0RB_1LB1LG_1LE---_0LC1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_19 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RE1RD_1LA1RA_0LF---_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_1LE1LD_1RA1LA_0RF---_1LA0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6677_20 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE1LD_1LB1RF_1RB1RD_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE1RD_1RB1LF_1LB1LD_0LA0LG_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_21 : ~halts (TM_from_str "1RB0RB_1LC0LF_0RD0LB_0LA1RE_1RF---_0RG0RC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0LD0RB_0RA1LE_1LF---_0LG0LC_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_22 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG1RD_0RA0LE_---1LF_1LC0LB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG1LD_0LA0RE_---1RF_1RC0RB_0RA1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1LE0LE_---0LF_1LB0LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1RE0RE_---0RF_1RB0RE_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6677_24 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RA_1RE0LG_1RF0LG_1LG1LC_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LA_1LE0RG_1LF0RG_1RG1RC_1RE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
