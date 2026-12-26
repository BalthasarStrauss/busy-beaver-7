(* CTL7D_1877.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1877) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_00 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RE_1LE0LD_1RA0LD_---1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0LE_1RE0RD_1LA0RD_---1LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_01 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RF_1LE0LE_1RF0LD_1RB1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD1LF_1RE0RE_1LF0RD_1LB1LG_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1877_02 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_0LE0RF_0LF0RB_0LG0LE_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RC_0RE0LF_0RF0LB_0RG0RE_1LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_03 : ~halts (TM_from_str "1RB0RC_0LC---_1RF1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LF1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_04 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RD1LC_1RG1LE_---0LF_1RA0LD_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LD1RC_1LG1RE_---0RF_1LA0RD_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_05 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LA1LD_0LC1LG_1RF0RB_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RA1RD_0RC1RG_1LF0LB_---0LA_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_06 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1LD_0LE1LD_1RF0LF_1RG1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_0LD1RD_0RE1RD_1LF0RF_1LG1RA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_07 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RF_1RE0RG_1LF0LG_1RA0LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0LF_1LE0LG_1RF0RG_1LA0RG_1RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1877_08 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RD_1LE1RF_1LB0RB_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD1LD_1RE1LF_1RB0LB_---0LG_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_09 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD0LE_1LA1RA_0LC0LG_1RA0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD0RE_1RA1LA_0RC0RG_1LA0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_10 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LG_1RF0RA_1LC1LE_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RG_1LF0LA_1RC1RE_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_11 : ~halts (TM_from_str "1RB0RC_1LA---_1LE0LD_1LC0RF_1RD0LC_1RD1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE0RD_1RC0LF_1LD0RC_1LD1LG_1LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_12 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LD1LC_1RE0LE_1RF0LG_1LC1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RD1RC_1LE0RE_1LF0RG_1RC1RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_13 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LD1LC_1RE0LE_1RF1LG_1LC1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RD1RC_1LE0RE_1LF1RG_1RC1RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_14 : ~halts (TM_from_str "1RB0RC_1LB1RA_0RB0RD_1LF1LE_0LF---_1LC0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_0LB0LD_1RF1RE_0RF---_1RC0RG_1RD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_15 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RE1LD_1LB1LC_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LE1RD_1RB1RC_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_16 : ~halts (TM_from_str "1RB0RC_1LC0LC_0RD1LD_1RA0LE_1LA1LF_0RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_0LD1RD_1LA0RE_1RA1RF_0LA1RG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_17 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_1LG1LB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_1RG1RB_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_18 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_0LC0LF_0LG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_0RC0RF_0RG1RB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_19 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE1RG_---0LF_0LG1LB_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE1LG_---0RF_0RG1RB_0LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_20 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RG0LD_1RA0LF_1RA0RD_0LB0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LG0RD_1LA0RF_1LA0LD_0RB0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_21 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0RD_0RB1RE_1LB---_1LG0LG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0LD_0LB1LE_1RB---_1RG0RG_0RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_22 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0RD_1RG0LB_0RE1LF_0LD1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0LD_1LG0RB_0LE1RF_0RD1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_23 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1RA_0RE0LG_1LF---_1LG1LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD1LA_0LE0RG_1RF---_1RG1RC_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1877_24 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE0LE_1LF0LE_1RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE0RE_1RF0RE_1LB0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
