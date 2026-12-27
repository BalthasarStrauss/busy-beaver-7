(* CTL7D_5877.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5877) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5877_00 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_0RF0LG_1LE1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_0LF0RG_1RE1LB_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5877_01 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LE0LD_0RC0LE_0LF0LD_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RE0RD_0LC0RE_0RF0RD_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LF1LD_1RA0LE_1RF0RB_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0RF1RD_1LA0RE_1LF0LB_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RG1LD_0RE1LF_---0RA_0LG0LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LG1RD_0LE1RF_---0LA_0RG0RF_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_04 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD0RF_1LE1LD_1LB1LF_0RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD0LF_1RE1RD_1RB1RF_0LG0LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_05 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_0RA1LE_1RG0LF_0RC0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_0LA1RE_1LG0RF_0LC0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_06 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD1LF_1LB1LE_0RG0LC_0LB0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD1RF_1RB1RE_0LG0RC_0RB0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_07 : ~halts (TM_from_str "1RB1RB_0RC1LB_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RB_1RD1LC_0RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_08 : ~halts (TM_from_str "1RB1RB_0RC1LG_0RD---_1LE0RF_1RD0LG_1RD0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RG_0LD---_1RE0LF_1LD0RG_1LD0LA_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_09 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD0RC_0RE---_0RF0LB_1LA0LC_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_0LD0LC_0LE---_0LF0RB_1RA0RC_1RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD1RA_1LD0LE_1LF0LF_1RC1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0LD1LA_1RD0RE_1RF0RF_1LC1RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_11 : ~halts (TM_from_str "1RB1RC_0RC1LA_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RA_1RD1LC_0RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_12 : ~halts (TM_from_str "1RB1RC_0RC1LA_1RD0LE_1LB0RE_0LB1LF_0RD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RA_1LD0RE_1RB0LE_0RB1RF_0LD0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_13 : ~halts (TM_from_str "1RB1RC_0RC1LF_1RD1RE_1LA0RG_0RF---_1RG0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1LD1LE_1RA0LG_0LF---_1LG0RD_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_14 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RG0RD_---0LE_1LF0RC_0RE1LB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LG0LD_---0RE_1RF0LC_0LE1RB_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_15 : ~halts (TM_from_str "1RB1RC_1LC0LD_---1RD_0RA0RE_1LF1RE_1LG0LD_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_---1LD_0LA0LE_1RF1LE_1RG0RD_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_16 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD0RA_0RF0LE_1LC0RF_1RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD0LA_0LF0RE_1RC0LF_1LG1LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_17 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1LF1LG_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1RF1RG_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_18 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD0RA_1LE1LA_1LF0RD_0LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD0LA_1RE1RA_1RF0LD_0RG0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5877_19 : ~halts (TM_from_str "1RB1RD_0RC0LF_0RD0RE_1RE0RG_1LF0RC_1LE1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_0LD0LE_1LE0LG_1RF0LC_1RE1RA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_20 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LB1RC_0LE0LF_---0RB_0LA1LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RD_1RB1LC_0RE0RF_---0LB_0RA1RG_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_21 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE0LE_1LE0RF_0RG1RD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE0RE_1RE0LF_0LG1LD_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_22 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_0RG1RF_0RD0LD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_0LG1LF_0LD0RD_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_23 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LE1RA_1RC1LF_0RD0LE_1RC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1RE1LA_1LC1RF_0LD0RE_1LC0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5877_24 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RE1LD_1RE0LB_1LD0RA_0LF0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LE1RD_1LE0RB_1RD0LA_0RF0LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
