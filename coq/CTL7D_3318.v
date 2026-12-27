(* CTL7D_3318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RC0LD_1LE1LB_0RB0LB_0RA---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LC0RD_1RE1RB_0LB0RB_0LA---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LD_1RE0LC_0LD0RF_1RA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RD_1LE0RC_0RD0LF_1LA0LD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RB_1LE1RA_0LF0LE_1LB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0LB_1RE1LA_0RF0RE_1RB0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_04 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0RA_0LE0LD_1RG1RF_1LD---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0LA_0RE0RD_1LG1LF_1RD---_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_05 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RA_0LE---_1LF1LF_1LG0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LA_0RE---_1RF1RF_1RG0RF_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_06 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RF0LC_1RA1LC_---0RE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LA_1LF0RC_1LA1RC_---0LE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_07 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RG_1RF0LE_1RD0LB_0LA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LG_1LF0RE_1LD0RB_0RA1LD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_08 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD1RF_1LE1RA_1LF0RB_1LB0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD1LF_1RE1LA_1RF0LB_1RB0RE_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD1LD_0LE1LF_1LF---_1RA0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0LD1RD_0RE1RF_1RF---_1LA0RC_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_10 : ~halts (TM_from_str "1RB1LA_0LA0LC_---0LD_1LE1LB_0RF1RE_1LG1RF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---0RD_1RE1RB_0LF1LE_1RG1LF_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_11 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_0LE0LG_1RF0RD_1RA1RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_---1RD_0RE0RG_1LF0LD_1LA1LE_1LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_12 : ~halts (TM_from_str "1RB1LA_0LC1LD_0RF1LA_---0LE_1RC0LG_1LE1RG_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_0LF1RA_---0RE_1LC0RG_1RE1LG_0LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_13 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LB1RF_0LA1LE_1RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RB1LF_0RA1RE_1LG1LC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_14 : ~halts (TM_from_str "1RB1LA_0RC0LF_0LD0RE_1LD0LA_1LD1RF_0RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0RD0LE_1RD0RA_1RD1LF_0LG1LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_15 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RC_1LB1RG_1LE1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LC_1RB1LG_1RE1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_16 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0LA_1RE---_1RF1RE_1LB0RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0RA_1LE---_1LF1LE_1RB0LE_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_17 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LA_1LE0LE_0LF0LD_0LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RA_1RE0RE_0RF0RD_0RG0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_18 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_1LE1LG_0LA0LF_1RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_1RE1RG_0RA0RF_1LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_19 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0LD_0RE1LG_1LF0LB_1RF1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0RD_0LE1RG_1RF0RB_1LF1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_20 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_0LE---_0LA1LE_1RG0LE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_0RE---_0RA1RE_1LG0RE_0RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_21 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_0RA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_0LA0RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_1RB0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_1LB0RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3318_23 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD1RE_1RE0LF_1LE0LD_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_0LD1LE_1LE0RF_1RE0RD_1LA0RA_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3318_24 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD1RC_0RE0RG_1LE1LF_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD1LC_0LE0LG_1RE1RF_1LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
