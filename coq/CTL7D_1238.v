(* CTL7D_1238.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1238) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LB_1LA1LB_1LG1RA_---0RB_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RB_1RA1RB_1RG1LA_---0LB_0RC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LE1LD_0LB0LA_0RB1RD_0LG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RE1RD_0RB0RA_0LB1LD_0RG0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA---_0RA0LB_0LG0LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA---_0LA0RB_0RG0RC_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA---_0RA0LG_0LE0LC_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA---_0LA0RG_0RE0RC_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA---_1LB0RA_0LG0LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA---_1RB0LA_0RG0RC_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA1RG_0RA0LB_1LD0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA1LG_0LA0RB_1RD0RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RF_0LE0LC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LF_0RE0RC_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RF_0LE0LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LF_0RE0RC_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_1LB0RA_0LE0LC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_1RB0LA_0RE0RC_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_1LB0RA_0LE0LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_1RB0LA_0RE0RC_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1238_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LE_1RF0RC_1RC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RE_1LF0LC_1LC0LA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RA1LD_1LA0LG_0RB1RE_---0LD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LA1RD_1RA0RG_0LB1LE_---0RD_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA0LB_0RA0LB_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LG0RD_1RA0RB_0LA0RB_0RD0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA1LB_1LB0RA_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LG0RD_1RA1RB_1RB0LA_0RD0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_15 : ~halts (TM_from_str "1RB1LF_1LC1RF_---1LD_1RE0LF_0LG0RB_1RG0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_---1RD_1LE0RF_0RG0LB_1LG0RD_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_16 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LE1RD_1LA0RC_0LC1RB_1RG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0RE1LD_1RA0LC_0RC1LB_1LG0RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_17 : ~halts (TM_from_str "1RB1LF_1LC1RF_0RE0LD_1RC0LB_1RA1RE_1LD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0LE0RD_1LC0RB_1LA1LE_1RD0LG_---1LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1238_18 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LG1LD_1RE0RG_---0RA_0LF1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RG1RD_1LE0LG_---0LA_0RF1LA_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_19 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RE1LD_0LC1LA_0RB1LD_1RG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1LE1RD_0RC1RA_0LB1RD_1LG0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1238_20 : ~halts (TM_from_str "1RB1LF_1LC1RG_---0LD_1LE0LA_0LF0LC_0RG0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_---0RD_1RE0RA_0RF0RC_0LG0LG_1LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_21 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LB_0RE1LE_1RA---_1LA0LF_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RB_0LE1RE_1LA---_1RA0RF_0LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_22 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_23 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---0LB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---0RB_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1238_24 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---1LB_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---1RB_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
