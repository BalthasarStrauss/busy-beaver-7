(* CTL7D_831.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 831) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_00 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RD1LE_---1LF_0LA0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LD1RE_---1RF_0RA0RG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_831_01 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RD_1RC0LE_1LA1LF_1RE1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LD_1LC0RE_1RA1RF_1LE1RG_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_831_02 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RD_1RC0LE_1RA1LF_1RE1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LD_1LC0RE_1LA1RF_1LE1RG_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1LA_1LE1RD_0LA1LF_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1RA_1RE1LD_0RA1RF_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_04 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1RA_1LE1RD_0LA1LF_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1LA_1RE1LD_0RA1RF_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_05 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1RE_1LC1LF_1LD1RE_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1LE_1RC1RF_1RD1LE_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_06 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1RF_1LE1RD_0LA1LF_1LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1LF_1RE1LD_0RA1RF_1RC1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD0RE_0LA1LC_1RF0LC_---0RG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD0LE_0RA1RC_1LF0RC_---0LG_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RE_1RB0LA_0RD0LF_0LG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD1LE_1LB0RA_0LD0RF_0RG1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RE_1RB0LA_0RD0LF_1LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD1LE_1LB0RA_0LD0RF_1RG1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RG_1RE0LF_0LA1LE_---1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_0LD0LG_1LE0RF_0RA1RE_---1RE_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_11 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RG0RE_0RF0LD_---0LA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RC0RA_1LG0LE_0LF0RD_---0RA_1RF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD0RG_1LE0RE_0LC0LF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD0LG_1RE0LE_0RC0RF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1LC_1LE0RF_0LA0LC_---0RG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD1RC_1RE0LF_0RA0RC_---0LG_1LE1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RG_0LE0LD_1RE1RF_0LA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD1LG_0RE0RD_1LE1LF_0RA0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_15 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RG_0LE1RB_0RG0LF_1RA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD1LG_0RE1LB_0LG0RF_1LA0RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_16 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RG_1LE1RB_---0LF_0RB0LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD1LG_1RE1LB_---0RF_0LB0RA_1LF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_17 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD---_1LE1RG_0LF1LF_0LB0LE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1LD---_1RE1LG_0RF1RF_0RB0RE_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_18 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD---_1LE1RG_0LF1LF_0LB0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1LD---_1RE1LG_0RF1RF_0RB0RE_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_19 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD0RG_1LE0LE_1RF0LC_0RA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0RD0LG_1RE0RE_1LF0RC_0LA0RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_831_20 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA0LG_0LC0RA_1RE1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0RF_1RA0RG_0RC0LA_1LE1RD_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_21 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0RB_0LE1RG_0LF1RB_1LF0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0LB_0RE1LG_0RF1LB_1RF0RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_22 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD1LE_1LB0RG_0LF1RB_1LF0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD1RE_1RB0LG_0RF1LB_1RF0RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_23 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD1RA_1LD0LA_1LF0RD_1LG0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD1LA_1RD0RA_1RF0LD_1RG0RF_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_831_24 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RE_0LA0LE_1RB1LF_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LE_0RA0RE_1LB1RF_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
