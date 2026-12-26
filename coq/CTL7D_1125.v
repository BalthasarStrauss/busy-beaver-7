(* CTL7D_1125.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1125) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_00 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RA0LD_1RE1LD_0RF1LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1LA0RD_1LE1RD_0LF1RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_01 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LF1LD_1LE1LD_0RB1RE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0RF1RD_1RE1RD_0LB1LE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_02 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LF1RD_1LE1LD_0RB1RE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0RF1LD_1RE1RD_0LB1LE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_03 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RD0LB_---1RE_1LA0LG_0RB1RC_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0LD0RB_---1LE_1RA0RG_0LB1LC_0RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RG0LD_0RE1LF_1RC0LA_0LE---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0LG0RD_0LE1RF_1LC0RA_0RE---_1LA0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1125_05 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LB_0RA0LC_1RF---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0RB_0LA0RC_1LF---_1RG0LD_0RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LC_1RA0LD_1RD0RB_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0RC_1LA0RD_1LD0LB_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_07 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LC_1RA0LD_1RD0RB_1RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0RC_1LA0RD_1LD0LB_1LG---_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0RC_0RA0RE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0LC_0LA0LE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0RC_0RA1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0LC_0LA1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_10 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1LB_1LE0LG_0RF0LA_0RB1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD1RB_1RE0RG_0LF0RA_0LB1LE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_11 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RB1RD_0RB0LA_1LD0LE_0RC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LB1LD_0LB0RA_1RD0RE_0LC0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_12 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1RD0RA_0LF1LE_---1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1LD0LA_0RF1RE_---1LC_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_13 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RA1RD_1RF0LA_1LD1LA_1RB0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0LA1LD_1LF0RA_1RD1RA_1LB0LC_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_14 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RE0LD_0LE---_0LF0RA_1RC1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0LE0RD_0RE---_0RF0LA_1LC1RG_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_15 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RF1RD_---0LA_0LB0LA_0RA1RC_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0LF1LD_---0RA_0RB0RA_0LA1LC_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_16 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RF1RD_---0LA_0LB0LA_0RA1RC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0LF1LD_---0RA_0RB0RA_0LA1LC_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_17 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RE0LA_---0RF_1LD1RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1LE0RA_---0LF_1RD1LG_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_18 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RE0LA_---0RF_1LD1RG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1LE0RA_---0LF_1RD1LG_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_19 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RE0LA_---1RF_1RF1LG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1LE0RA_---1LF_1LF1RG_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_20 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RE0LA_---1RF_1RF1LG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1LE0RA_---1LF_1LF1RG_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_21 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0RC_1RA1LD_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0LC_1LA1RD_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_22 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD1RC_1RC1LA_1RF0LD_0LE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD1LC_1LC1RA_1LF0RD_0RE0RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_23 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LF0LD_0LE---_0RE1LF_0LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RF0RD_0RE---_0LE1RF_0RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1125_24 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
