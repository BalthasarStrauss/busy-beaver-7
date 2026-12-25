(* CTL7D_641.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 641) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_00 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RA_1LA0RG_0RD0LF_1LE0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LA_1RA0LG_0LD0RF_1RE0RD_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_01 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD0RG_1LE0RD_0LF0LD_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1LD0LG_1RE0LD_0RF0RD_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_02 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD1RG_1LE0LA_0LF0LD_1RE1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1LD1LG_1RE0RA_0RF0RD_1LE1RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_03 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0LA_1RB0LE_1RF0LD_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0RA_1LB0RE_1LF0RD_1LB0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_04 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0RF_1LE0LC_0RB0LD_1RG---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0LF_1RE0RC_0LB0RD_1LG---_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_05 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0RF_1LE0LC_0RB0LD_1RG---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0LF_1RE0RC_0LB0RD_1LG---_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_06 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1LF_1RA0RG_0LF1RA_1LC0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1RD1RF_1LA0LG_0RF1LA_1RC0LD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_07 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1LF_1RA1RG_0LF1RA_1LC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1RD1RF_1LA1LG_0RF1LA_1RC0LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_08 : ~halts (TM_from_str "1RB0RE_0RC1RD_1RD0RG_1LE1RA_1LA0LF_0LE0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1LD0LG_1RE1LA_1RA0RF_0RE0LC_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_09 : ~halts (TM_from_str "1RB0RE_0RC1RD_1RD0RG_1LE1RA_1LA0LF_0LE0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1LD0LG_1RE1LA_1RA0RF_0RE0LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_10 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RG_1RA0LF_1LF1RA_0LD1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LG_1LA0RF_1RF1LA_0RD1RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_11 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_1LE0LE_1RA0LB_0LG0RD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD---_1RE0RE_1LA0RB_0RG0LD_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_12 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD---_1LE0LE_1RB0LD_0LA0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD---_1RE0RE_1LB0RD_0RA0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_13 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD---_1LE0LE_1RB0LD_0LA0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD---_1RE0RE_1LB0RD_0RA0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_14 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LA_1LC1RG_1RB0LC_---0RD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RA_1RC1LG_1LB0RC_---0LD_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_641_15 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD---_1RE1LF_1LD1RA_1RA1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0RD---_1LE1RF_1RD1LA_1LA1RG_1RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_16 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD0LC_1LE0RF_1RA0LF_1LC0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0RD0RC_1RE0LF_1LA0RF_1RC0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_17 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD1RD_1LE0LF_1RA0LD_0LA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0RD1LD_1RE0RF_1LA0RD_0RA1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_18 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LE_0LE0LC_1RF0LC_0RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RE_0RE0RC_1LF0RC_0LA0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_19 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD0LF_1LE0LF_1RA0LD_1LD0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD0RF_1RE0RF_1LA0RD_1RD0LA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_20 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD1LF_1LE0LF_1RA0LD_1LD0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD1RF_1RE0RF_1LA0RD_1RD0LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_641_21 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LB_1RE0LD_0RF0RA_0RG---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_0RD1RB_1LE0RD_0LF0LA_0LG---_1RD0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_22 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD0LE_1LE0RE_1RF0LC_0RA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD0RE_1RE0LE_1LF0RC_0LA0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_23 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LD_0RE0LG_1LF1RD_0LA---_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD0RD_0LE0RG_1RF1LD_0RA---_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_641_24 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LD_1RA0LE_1RF1LE_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD0RD_1LA0RE_1LF1RE_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
