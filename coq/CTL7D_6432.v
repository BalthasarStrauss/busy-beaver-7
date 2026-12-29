(* CTL7D_6432.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6432) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE---_1LF0LA_1LG1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE---_1RF0RA_1RG1RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6432_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_1LF0LA_1RF0LF_1LF0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LE_1RF0RA_1LF0RF_1RF0LG_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_02 : ~halts (TM_from_str "1RB1RB_0RC0LF_0RD0RG_1LD1LE_1RA1RC_1LF1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_0LD0LG_1RD1RE_1LA1LC_1RF1LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6432_03 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0RB_1LE0LF_1RF0LC_0LE1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0LB_1RE0RF_1LF0RC_0RE1RG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_04 : ~halts (TM_from_str "1RB1RC_0RC0RB_1RD0LE_1LE1RA_---1LF_0RA1LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_1LD0RE_1RE1LA_---1RF_0LA1RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_05 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LC1LA_0RG1LF_0RB0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RC1RA_0LG1RF_0LB0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_06 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LD1LA_1RG1LF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RD1RA_1LG1RF_0LB0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RC_1LE0LF_1LG1LA_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LC_1RE0RF_1RG1RA_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_08 : ~halts (TM_from_str "1RB1RD_0RC1LC_1RD1LG_1LE0RB_---0LF_0LB0LA_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RC_1LD1RG_1RE0LB_---0RF_0RB0RA_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_0LF0LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_0RF0RG_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_10 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0RF_1RA---_0LF0LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0LF_1LA---_0RF0RG_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_11 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_0RG1LF_0RB0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_0LG1RF_0LB0LF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_12 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RB_0LE---_1LF1LA_0LG0RB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD0LB_0RE---_1RF1RA_0RG0LB_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE0LD_0RB---_1RF1LF_0LG0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RE0RD_0LB---_1LF1RF_0RG0LA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LD_0RB1LE_0RB0LC_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RD_0LB1RE_0LB0RC_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_15 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LF0LD_1RE---_0RF0LF_0LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RF0RD_1LE---_0LF0RF_0RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6432_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_---1RD_1LE0LE_0RF1LD_0RA1RB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---1LD_1RE0RE_0LF1RD_0LA1LB_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
