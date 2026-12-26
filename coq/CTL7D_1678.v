(* CTL7D_1678.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1678) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1LE1LD_1RF1RA_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1RE1RD_1LF1LA_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RD0LC_1LB1RA_1RD0LF_0LE1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0LD0RC_1RB1LA_1LD0RF_0RE1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LA1LD_0LE0LB_0RF0LC_0RE---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RA1RD_0RE0RB_0LF0RC_0LE---_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LB_0RA0LC_0RA1RF_1RD---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RB_0LA0RC_0LA1LF_1LD---_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_04 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LB_0RA0LC_0RF1RD_1LC0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RB_0LA0RC_0LF1LD_1RC0LD_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_05 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_0LE1LD_0RF0RG_1LA---_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_0RE1RD_0LF0LG_1RA---_1LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_0LE1LD_1RF0RG_1RG---_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_0RE1RD_1LF0LG_1LG---_1LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RA0RF_0RC0LD_1LB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_1LA0LF_0LC0RD_1RB1LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1678_08 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF1LD_1RE0LC_---0RD_0LG1RB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RF1RD_1LE0RC_---0LD_0RG1LB_1LF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LG1LD_1RA0LG_---1LF_1RA0RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RG1RD_1LA0RG_---1RF_1LA0LB_1LF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_1LC1LF_1RC0RC_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LA0RD_1RC1RF_1LC0LC_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LC_1LA0RB_---1LF_0LB0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD0RC_1RA0LB_---1RF_0RB0RF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_12 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LC_1LE0RB_1LF0LF_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD0RC_1RE0LB_1RF0RF_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LC_1RE1LA_1LE0RF_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD0RC_1LE1RA_1RE0LF_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_14 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LD_1RA0LC_0RF0RC_1RC0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD1RD_1LA0RC_0LF0LC_1LC0RB_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_15 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LD_1RA0LC_0RF0RC_1RC0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD1RD_1LA0RC_0LF0LC_1LC0RB_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_16 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE0LD_1LE1LF_0RD1RA_1LC1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE0RD_1RE1RF_0LD1LA_1RC1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_17 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE0LD_1RC0LD_1LE0RF_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE0RD_1LC0RD_1RE0LF_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_18 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0LA_0LF1LE_1LD0RA_0LG0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0RA_0RF1RE_1RD0LA_0RG0LE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_19 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RA_0LF1LC_1LD1RG_1RG1LD_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0LA_0RF1RC_1RD1LG_1LG1RD_0LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_20 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RD_1LE1RD_0RG0LF_1LC0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0LD_1RE1LD_0LG0RF_1RC0RB_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_21 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RD_1LE1RD_0RG0LF_1LC0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0LD_1RE1LD_0LG0RF_1RC0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_22 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1LD_1RE1LC_0RA1RF_0RG0LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD1RD_1LE1RC_0LA1LF_0LG0RC_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_23 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RF_1LE1LD_0RF0LG_1RA0LA_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD1LF_1RE1RD_0LF0RG_1LA0RA_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1678_24 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RA_0LE0LD_1LF1RG_0RC0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0LD0LA_0RE0RD_1RF1LG_0LC0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
