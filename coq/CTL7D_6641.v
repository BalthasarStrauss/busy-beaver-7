(* CTL7D_6641.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6641) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RG_1LE0LA_0LF---_0RB0LB_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LG_1RE0RA_0RF---_0LB0RB_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_01 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LD1RG_0LE1LD_1RA1LF_1LE1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RD1LG_0RE1RD_1LA1RF_1RE1RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_02 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RC_1RA1LF_0LC0RB_0LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD1LC_1LA1RF_0RC0LB_0RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_03 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RG0RB_1LE0LF_1RD0LD_1LE0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LG0LB_1RE0RF_1LD0RD_1RE0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6641_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD0LB_---0LE_1LF0RA_1RF1RE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD0RB_---0RE_1RF0LA_1LF1LE_1RC0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6641_05 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_06 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_0RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_0LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RC_0LB0LD_1RD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LC_0RB0RD_1LD1LG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RG_1RE0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LG_1LE0RC_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RD_0LE0RC_0RF0LD_0LG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LD_0RE0LC_0LF0RD_0RG0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6641_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LC_0RB1LC_1RC1RF_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0RC_0LB1RC_1LC1LF_0LA1LF_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LC_0RB1RE_0RF0LA_1LB0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RC_0LB1LE_0LF0RA_1RB0LG_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LC_0RB1RE_0RF0LA_1LC0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RC_0LB1LE_0LF0RA_1RC0LG_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LF_1LE1RA_1RG0RD_0RB0LA_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RF_1RE1LA_1LG0LD_0LB0RA_1RF1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0LA_1RB1RG_1RF1RB_1LG0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0RA_1LB1LG_1LF1LB_1RG0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6641_15 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1RG_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_16 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_1LE0LB_---1LB_1RD1RF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_1LD1LA_1RE0RB_---1RB_1LD1LF_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_17 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE0RD_1LA1RC_1LF1RG_0LA1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0LE0LD_1RA1LC_1RF1LG_0RA1RF_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_18 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD1LC_1LE0RF_1RF0LE_1LB0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD1RC_1RE0LF_1LF0RE_1RB0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_19 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RC1RF_1RD---_0RB0LA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LC1LF_1LD---_0LB0RA_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6641_20 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA1LD_0LE---_1RF0RG_1LE0RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA1RD_0RE---_1LF0LG_1RE0LA_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_21 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0LG_1RD1LE_0RC1RF_1RA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0RG_1LD1RE_0LC1LF_1LA0LE_0RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RG_0LF1LE_0RG1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LG_0RF1RE_0LG1RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_23 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_1RA1LB_1LA0RD_1LG0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_1LA1RB_1RA0LD_1RG0LG_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6641_24 : ~halts (TM_from_str "1RB1RC_1LA0LG_0RG0LD_0RF1LE_0LD0LB_1RA---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RG_0LG0RD_0LF1RE_0RD0RB_1LA---_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
