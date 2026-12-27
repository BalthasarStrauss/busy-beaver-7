(* CTL7D_2641.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2641) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD---_0RE1RA_1LE0LF_1LE0LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD---_0LE1LA_1RE0RF_1RE0RA_1RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_01 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_0LE0RG_1LC---_1RA1RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_0RE0LG_1RC---_1LA1LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1RA1LB_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1LA1RB_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_03 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE0LE_0RF---_1LF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE0RE_0LF---_1RF1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_04 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RG0LD_1LE0RF_1RD---_1LF1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LG0RD_1RE0LF_1LD---_1RF1RB_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_05 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RE1LD_1LC0LA_---0RB_1RG0RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1LE1RD_1RC0RA_---0LB_1LG0LC_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_06 : ~halts (TM_from_str "1RB0RA_0LC0RG_0RD1LD_1RE0LA_1LC0RF_1RD---_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_0LD1RD_1LE0RA_1RC0LF_1LD---_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA0RG_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD1LB_1RA0RE_0LF0LD_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD1RB_1LA0LE_0RF0RD_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0RD_---1RE_1RF1LF_1LD0LB_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0LD_---1LE_1LF1RF_1RD0RB_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_10 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE0LD_0LB0LD_1RF0LC_0RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_0RE0RD_0RB0RD_1LF0RC_0LE0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_11 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1LE_1RA0LC_1LD1LF_0LC0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LD_1RD1RE_1LA0RC_1RD1RF_0RC0RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_12 : ~halts (TM_from_str "1RB0RB_0LC0RC_0LD1LC_1RE0LE_1RF1LG_1LC1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_0RD1RC_1LE0RE_1LF1RG_1RC1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RA1LD_0LE1LD_1RC0LE_1RG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1LA1RD_0RE1RD_1LC0RE_1LG1RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_14 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD1RC_1LE0LD_1RA1LF_1LG---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LA_1RD1LC_1RE0RD_1LA1RF_1RG---_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_15 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LG_1RE---_1RF0RA_1LG1LF_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD0RG_1LE---_1LF0LA_1RG1RF_0RC1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_16 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LA_1RE0LE_0RF1LG_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RA_1LE0RE_0LF1RG_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_17 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1LA_0LF1RE_0RD1LG_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1RA_0RF1LE_0LD1RG_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_18 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LF0LD_1RE0LE_0RB1LG_0LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RF0RD_1LE0RE_0LB1RG_0RD0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_19 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LC_0RE0LB_1RF0LB_0RA1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RC_0LE0RB_1LF0RB_0LA1LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_20 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LE0LD_0LC0LF_1RA1RE_0RE1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RE0RD_0RC0RF_1LA1LE_0LE1LB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RE0LD_1LE1LF_0RB0LB_1LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LE0RD_1RE1RF_0LB0RB_1RD0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_22 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB0LF_0LG0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB0RF_0RG0LF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2641_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB0LF_0LG1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB0RF_0RG1LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2641_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LA1LD_0RE0LC_1RG0LF_1RA0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RA1RD_0LE0RC_1LG0RF_1LA0LE_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
