(* CTL7D_6009.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6009) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6009_00 : ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RF_1LE1RE_0LF0LA_0RB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_0RD1LF_1RE1LE_0RF0RA_0LB1LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LB1LD_1LA1LG_1LA1RF_1LB0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RB1RD_1RA1RG_1RA1LF_1RB0LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6009_02 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0LB_0RB1LE_1RG0LA_1RD---_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0RB_0LB1RE_1LG0RA_1LD---_1RE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA1LG_1RB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LD_0LB1RE_1RA1RG_1LB0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_04 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD1LE_1LB1RF_0LB0LG_1RD0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD1RE_1RB1LF_0RB0RG_1LD0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_0LE0RC_0RF1LE_0RA1LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_0RE0LC_0LF1RE_0LA1RC_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_06 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RC_1LE1LA_1RF0RF_---0RC_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LC_1RE1RA_1LF0LF_---0LC_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6009_07 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LC_0RE0LF_1LF1RA_1LC1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD0RC_0LE0RF_1RF1LA_1RC1LC_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_08 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LD0LC_1LE0RF_1RF0LG_1LC0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0RD0RC_1RE0LF_1LF0RG_1RC0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_09 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RC_1LF0LE_0RF1LE_0LD1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0LC_1RF0RE_0LF1RE_0RD1LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_10 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RA0RD_0RE0LG_1LA1RE_---1LD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RF_1LA0LD_0LE0RG_1RA1LE_---1RD_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE1RG_0RB0LF_1LA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE1LG_0LB0RF_1RA1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LF_0RB0LF_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RF_0LB0RF_1RA1RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LE_1RA0LG_0RB0LF_1LA---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RE_1LA0RG_0LB0RF_1RA---_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_14 : ~halts (TM_from_str "1RB0LC_0RC1RC_0RD0LF_0RE1LD_1LE1LA_0RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_0LD0RF_0LE1RD_1RE1RA_0LG1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_0RB1LB_1RF1RB_---1RG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LG_0LB1RB_1LF1LB_---1LG_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6009_17 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_1RE---_0RF0LF_0RG0RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RA_1LE---_0LF0RF_0LG0LD_0RB1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_18 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LF_0RD0RB_0LF0RG_0LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RF_0LD0LB_0RF0LG_0RD1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_19 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LE_0RC---_1LF0LA_1LG0RF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1RE_0LC---_1RF0RA_1RG0LF_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_20 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RE0LD_1RE0LF_1LF---_0RG1LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_0LE0RD_1LE0RF_1RF---_0LG1RA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RF1LD_0LE1LA_1RF1RG_0RB---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LF1RD_0RE1RA_1LF1LG_0LB---_0LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_22 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LD0RB_0LA1LE_1LF---_0RB1LG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_1RD0LB_0RA1RE_1RF---_0LB1RG_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1RE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1LE0LG_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6009_24 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0LD_1LF0RA_0RE1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LA_0RE0RD_1RF0LA_0LE1RG_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
