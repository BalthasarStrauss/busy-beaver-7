(* CTL7D_268.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 268) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LB1LG_0RA1LE_1RF0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE1RD_0RB1RG_0LA1RE_1LF0RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_268_01 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_0LE0LA_1LF1RB_0LG0LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_---1RD_0RE0RA_1RF1LB_0RG0RG_1LG1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---0RC_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---0LC_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_03 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---0RC_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---0LC_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---0RC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---0LC_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_05 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---0RC_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---0LC_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_06 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RA1LD_0LE0LA_0RF1LE_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LA1RD_0RE0RA_0LF1RE_1RA1LF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RF0LD_1RE1LD_1LA0RA_0LG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LF0RD_1LE1RD_1RA0LA_0RG---_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_08 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF0RD_1LC1RE_1RC0RA_1LE1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RF0LD_1RC1LE_1LC0LA_1RE1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_09 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RC1LD_1LE1RB_0RF0LG_---1RB_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LC1RD_1RE1LB_0LF0RG_---1LB_0LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_10 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_11 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_12 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RE0LD_1RC0LE_0RF1LE_0LA1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LE0RD_1LC0RE_0LF1RE_0RA1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RF0LD_1RE1LD_1LA0RA_1RE---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LF0RD_1LE1RD_1RA0LA_1LE---_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_14 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0LD_1RE0RG_1LF1RF_1RB0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD0RD_1LE0LG_1RF1LF_1LB0RG_0RA1RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_15 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RC_0LE1LA_1LF0LA_1RG1LF_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LC_0RE1RA_1RF0RA_1LG1RF_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_16 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_1RF0LC_0LD1LB_0RG0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_1LF0RC_0RD1RB_0LG0RF_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_17 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RG_1LF1RE_0RA1LE_1RC0LD_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LG_1RF1LE_0LA1RE_1LC0RD_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_18 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RE_1RG0LC_0RF1LF_0RA1RC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LE_1LG0RC_0LF1RF_0LA1LC_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_19 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RG_0LE0LA_1LF0LF_0RC0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LG_0RE0RA_1RF0RF_0LC0RD_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_20 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LG_1LE0RF_1LC0LE_1LC1RF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD1RG_1RE0LF_1RC0RE_1RC1LF_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_21 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD---_1LC0LE_1RF1LE_0RG0RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD---_1RC0RE_1LF1RE_0LG0LD_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_22 : ~halts (TM_from_str "1RB0LC_1RC0LB_0LD0LE_1LG0RE_0RF---_1RG0RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RB_0RD0RE_1RG0LE_0LF---_1LG0LG_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_268_23 : ~halts (TM_from_str "1RB0LC_1RC0LC_0LD0RG_1LB1LE_1LD1LF_1LG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RC_0RD0LG_1RB1RE_1RD1RF_1RG---_0LA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_268_24 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RG_1RA0LE_1LA0LF_0LE1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LG_1LA0RE_1RA0RF_0RE1RD_1LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
