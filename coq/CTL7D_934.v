(* CTL7D_934.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 934) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0RG_1LA0RA_0LD1RF_---1RC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0LG_1RA0LA_0RD1LF_---1LC_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_934_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1LA_1LA1LF_1RC0RC_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD1RA_1RA1RF_1LC0LC_1RG0RC_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1LB_1LA1RG_0LB0RF_1RE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD1RB_1RA1LG_0RB0LF_1LE0LD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_03 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LA_1RE0LE_1LA1RG_1RD---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RA_1LE0RE_1RA1LG_1LD---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_04 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LA_0RD0LE_1LA---_1RB1RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0RA_0LD0RE_1RA---_1LB1LG_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_05 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LA_1RE0LC_1RB0RD_1RG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0RA_1LE0RC_1LB0LD_1LG---_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_06 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LG_0RD0LE_1LA---_1RB1RG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0RG_0LD0RE_1RA---_1LB1LG_0LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_07 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1LA_1RE0LC_1RG0RC_0RD1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD1RA_1LE0RC_1LG0LC_0LD1LF_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_08 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RC1LD_1LA0LE_0RE1LA_1RD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LC1RD_1RA0RE_0LE1RA_1LD1LG_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_09 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LA_0RE---_1RF0LB_1RA0LG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RA_0LE---_1LF0RB_1LA0RG_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_10 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LA_0RE---_1RF0LB_1RA0LG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RA_0LE---_1LF0RB_1LA0RG_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_11 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LA_0RE---_1RF0LB_1RA1RF_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RA_0LE---_1LF0RB_1LA1LF_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_12 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LA_0RE---_1RF0LB_1RA1RF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RA_0LE---_1LF0RB_1LA1LF_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_13 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LA_0RE---_1RF0LC_1RA0LG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RA_0LE---_1LF0RC_1LA0RG_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_14 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LA_0RE---_1RF0LC_1RA1RF_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RA_0LE---_1LF0RC_1LA1LF_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_15 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LC_1RE0LE_1RF1LG_1LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RC_1LE0RE_1LF1RG_1RC1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_16 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1LA0RE_1RC---_0RB0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1LD0RF_1RA0LE_1LC---_0LB0LA_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_17 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1LA0RE_1RC---_1RB0RA_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1LD0RF_1RA0LE_1LC---_1LB0LA_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_18 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0RB_1RE0LE_0RF1LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0LB_1LE0RE_0LF1RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_19 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0RB_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0LB_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_20 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0RD_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0LD_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_21 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_22 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_23 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1RB_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1LB_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_934_24 : ~halts (TM_from_str "1RB1LC_0LA1LA_1RD1LC_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_1LD1RC_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
