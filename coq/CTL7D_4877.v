(* CTL7D_4877.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4877) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA1RA_0LA0RG_0LA1RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA1LA_0RA0LG_0RA1LG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1LA---_1LF0LA_1LG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_1RA---_1RF0RA_1RG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_02 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0LA_1LE0LF_1RB0LD_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0RA_1RE0RF_1LB0RD_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0LA_1LE0LG_0RD0LF_0LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0RA_1RE0RG_0LD0RF_0RG1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0LA_1LA1RF_0LA1LA_---1RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0RA_1RA1LF_0RA1RA_---1LG_1LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LA_0LA0RE_1LA0RG_1RD1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RA_0RA0LE_1RA0LG_1LD1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RC_1RE0LD_1LA1LC_0RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LC_1LE0RD_1RA1RC_0LD0LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1LF_1RE---_1LA0LA_0RE0RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD1RF_1LE---_1RA0RA_0LE0LF_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_08 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1RC_1LA0LG_0RB1LF_0LC---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD1LC_1RA0RG_0LB1RF_0RC---_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_09 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1RC_1LA0LG_0RB1LF_0LC---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD1LC_1RA0RG_0LB1RF_0RC---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_10 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0RF_0LA0RB_1LF---_0LG0LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0LF_0RA0LB_1RF---_0RG0RE_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_1LA1LD_0LD1LE_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_1RA1RD_0RD1RE_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_12 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RG_1RA1LF_---0LF_0LA0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LG_1LA1RF_---0RF_0RA0RD_1LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD1RC_1LA0LF_0LC1LG_1RB0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD1LC_1RA0RF_0RC1RG_1LB0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LG_1LA0LF_1RF0LA_1LC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RG_1RA0RF_1LF0RA_1RC0LE_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_15 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RC_1LA0LG_0RE1LF_0LC---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LC_1RA0RG_0LE1RF_0RC---_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_16 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RC_1LA0LG_0RE1LF_0LC---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LC_1RA0RG_0LE1RF_0RC---_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_17 : ~halts (TM_from_str "1RB1LE_1LC0LA_---1LD_1LA1LA_0RF0LG_0RA1RE_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_---1RD_1RA1RA_0LF0RG_0LA1LE_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_18 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1LG_0LD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_19 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1LG_1RA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_20 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD0LB_1RA1RE_0LF1LF_---0RC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD0RB_1LA1LE_0RF1RF_---0LC_1RF1RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_21 : ~halts (TM_from_str "1RB1LE_1LC0RE_---1LD_1LE1LF_1RA0LE_1LG0RB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_---1RD_1RE1RF_1LA0RE_1RG0LB_1RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_22 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LE_1LA1LB_1RA0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RE_1RA1RB_1LA0LG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4877_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE1LG_1LA1LB_1RA1RB_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE1RG_1RA1RB_1LA1LB_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4877_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA0LD_1LE---_1LA1LB_1RB1RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA0RD_1RE---_1RA1RB_1LB1LG_0RB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
