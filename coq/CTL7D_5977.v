(* CTL7D_5977.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5977) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_00 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RD1RC_0RE0LB_1RF0RD_1RG---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RA_0LD1LC_0LE0RB_1LF0LD_1LG---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_01 : ~halts (TM_from_str "1RB0LE_1LC1RA_---0RD_0LE1RD_0LG1LF_0LA0RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_---0LD_0RE1LD_0RG1RF_0RA0LB_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5977_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RA0RC_1LF1RC_---1LG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LA0LC_1RF1LC_---1RG_0LE1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1LB0LA_0RF0RG_0RD---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1RB0RA_0LF0LG_0LD---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5977_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD1RD_0RF1LA_0LF0LG_1RA---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0RD1LD_0LF1RA_0RF0RG_1LA---_0RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1LF1LE_---0RC_0RG1LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_1RF1RE_---0LC_0LG1RA_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE0RE_1LF0LC_0RG---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE0LE_1RF0RC_0LG---_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_07 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1RC_1LE---_1LF0LA_0LG1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1LC_1RE---_1RF0RA_0RG1RE_0LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LA_0LE1RE_0RA0LC_0LG---_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RA_0RE1LE_0LA0RC_0RG---_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LD_1RG1RB_0LC1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RD_1LG1LB_0RC1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_0RD1LA_1RA0RG_0LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LF0RD_0LD1RA_1LA0LG_0RE1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LF_1LF0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RF_1RF0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_12 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LE0RD_0RB1RD_0RC1LA_0LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RE0LD_0LB1LD_0LC1RA_0RG0RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5977_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0LD_1RA0LC_0RF0LB_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0RD_1LA0RC_0LF0RB_0LA0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5977_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0LE1LC_1RA0LC_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB0RD_0RE1RC_1LA0RC_1LC0LG_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5977_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RB_0LE1RF_1LE1LB_1LG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LB_0RE1LF_1RE1RB_1RG---_0LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_16 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_0LG0LE_1LA0RE_0LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RG0RE_1RA0LE_0RC0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_17 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1RG_0RB1RE_---1LA_0LA0LC_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD1LG_0LB1LE_---1RA_0RA0RC_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_18 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LA_1RA1LE_1LG0LA_1LE0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RA_1LA1RE_1RG0RA_1RE0LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_19 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_0LC0LC_0RC1RG_---1LB_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RA_0RC0RC_0LC1LG_---1RB_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_20 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD---_1LB0LA_1LA0RE_1RG1LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD---_1RB0RA_1RA0LE_1LG1RG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5977_21 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1RC_1LE1LG_0LA0LF_0RD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1LC_1RE1RG_0RA0RF_0LD0RE_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_22 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1LC_1RE0RC_---1RF_1LE1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RD1RC_1LE0LC_---1LF_1RE1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_23 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RB1LC_1RE1RA_1LF0RF_---0RD_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LB1RC_1LE1LA_1RF0LF_---0LD_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5977_24 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LB_0RE1RD_1LE1LF_1LC0LA_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RB_0LE1LD_1RE1RF_1RC0RA_0LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
