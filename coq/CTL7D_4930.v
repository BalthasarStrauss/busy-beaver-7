(* CTL7D_4930.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4930) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC0RA_0LG1RF_---0LD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC0LA_0RG1LF_---0RD_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1RA1LC_0LG0RF_---1RB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1LA1RC_0RG0LF_---1LB_0RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_0RF1RA_0RG0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_0LF1LA_0LG0LF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_0RF1RA_1RG0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_0LF1LA_1LG0LF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RD_1LA0RE_---1LC_0RA1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA1LD_1RA0LE_---1RC_0LA1LG_0LB1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_---0LE_1RA0LG_0RA1RE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_---0RE_1LA0RG_0LA1LE_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0RE0LA_---1LC_0RG1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0LE0RA_---1RC_0LG1LA_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RF_1LA0LE_0LG1LD_1LE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LF_1RA0RE_0RG1RD_1RE1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1LF_1LA0LE_0LG1LD_1LE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1RF_1RA0RE_0RG1RD_1RE1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA---_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA---_1LA0LE_1RF1LE_0RD0RF_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RB0LE_1RF0LD_1RB---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LD_1LB0RE_1LF0RD_1LB---_0LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RD_0LF1LE_0RC0LA_---0LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LD_0RF1RE_0LC0RA_---0RC_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_12 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD0RE_1LB0LB_0LF0RF_0LG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1LD0LE_1RB0RB_0RF0LF_0RG1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_13 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LA0RE_1RB0LB_---1RF_1LG1RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RC_1RA0LE_1LB0RB_---1LF_1RG1LB_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_14 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RB_0RF0LA_0RD0RD_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LB_0LF0RA_0LD0LD_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_15 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0RB_1LB0LE_1LB0LF_0LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0RA0LB_1RB0RE_1RB0RF_0RG0RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_16 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RE_0RE0LD_0LF0RF_1RG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LE_0LE0RD_0RF0LF_1LG1RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_17 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1RE0LD_1LF1LC_0LC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1LE0RD_1RF1RC_0RC1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_18 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RE_1RE0LA_1RC0LF_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LE_1LE0RA_1LC0RF_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_19 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA1RE_1LF0LA_0RB1RA_---0LG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA1LE_1RF0RA_0LB1LA_---0RG_1RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_20 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_0LE1LF_0LA1LF_1LA0RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_0RE1RF_0RA1RF_1RA0LB_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_0LE1LF_0LA1LF_1LA0RB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_0RE1RF_0RA1RF_1RA0LB_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_22 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD1RG_0LA0RG_---1LF_1LD1LA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1LD1LG_0RA0LG_---1RF_1RD1RA_0LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4930_23 : ~halts (TM_from_str "1RB1LE_0LC0LD_0LB0RD_1RE1RF_1LA0LA_0RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RD_0RB0LD_1LE1LF_1RA0RA_0LG---_0LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4930_24 : ~halts (TM_from_str "1RB1LE_0LC0RA_---0LD_1LA1LG_0RF1RC_0RD1RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_---0RD_1RA1RG_0LF1LC_0LD1LF_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
