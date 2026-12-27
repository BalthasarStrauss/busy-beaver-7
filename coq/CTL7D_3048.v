(* CTL7D_3048.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3048) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RG_---0LE_1LA1LE_1RA1RF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LG_---0RE_1RA1RE_1LA1LF_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_01 : ~halts (TM_from_str "1RB0RG_1RC1LG_0RD0RB_1LE0LA_0LF---_1LB0LF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_0LD0LB_1RE0RA_0RF---_1RB0RF_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_02 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RA_1LE0LD_1LF1LE_0RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD1LA_1RE0RD_1RF1RE_0LG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_03 : ~halts (TM_from_str "1RB1LA_0LC0RA_---1LD_1LE0LB_0LF0LE_1RF1RG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_---1RD_1RE0RB_0RF0RE_1LF1LG_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LE1RE_1LD0LF_1RA0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RE1LE_1RD0RF_1LA0RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_05 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0LA_1LD1RE_1RF0LE_1RA---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_0LD0RA_1RD1LE_1LF0RE_1LA---_0LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_06 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD1LB_1RA1RE_0RG0RF_0RC0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD1RB_1LA1LE_0LG0LF_0LC0LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG1LD_1RC1LE_0RE0LF_1LA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG1RD_1LC1RE_0LE0RF_1RA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0RG_0LF0RG_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0LG_0RF0LG_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LG_---0RF_0LC1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RG_---0LF_0RC1LA_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1RD_1LE1LD_0LF0LF_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1LD_1RE1RD_0RF0RF_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LF_1LF0LB_1LB0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RF_1RF0RB_1RB0LG_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LD0LC_0LE0RB_1RE1LF_---1RD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_0RD0RC_0RE0LB_1LE1RF_---1LD_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_13 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LA1RB_0RD1RE_0RB1LF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1RA1LB_0LD1LE_0LB1RF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_14 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LA0LD_1RE0LF_0RE1RF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RE_1RA0RD_1LE0RF_0LE1LF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_15 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RG_1RE1LD_0RB0LF_0LD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LG_1LE1RD_0LB0RF_0RD1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3048_16 : ~halts (TM_from_str "1RB1LA_1RC0LD_0RD0RF_1LE0LE_1LF1LF_0LG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0LD0LF_1RE0RE_1RF1RF_0RG0RA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3048_17 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RG_1LE0LE_1LB1LF_---0LA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LG_1RE0RE_1RB1RF_---0RA_1LC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_18 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LA_0LG1LE_0RA0LF_0LE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RA_0RG1RE_0LA0RF_0RE0RD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_19 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1LF0LF_1LA0RG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---0RE_1RF0RF_1RA0LG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_20 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1LF1LE_0RA0LD_0RG0RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1RF1RE_0LA0RD_0LG0LE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_21 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1LF_---0LE_1RF0LB_0RG1RF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1RF_---0RE_1LF0RB_0LG1LF_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_22 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LD_---0RD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RD_---0LD_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_23 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3048_24 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LD_1LD0LA_0RF0RG_0RD0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RD_1RD0RA_0LF0LG_0LD0LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
