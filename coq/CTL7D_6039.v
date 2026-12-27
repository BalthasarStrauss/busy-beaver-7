(* CTL7D_6039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6039) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_00 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RA_1LE0LD_1RC1LF_0LG1RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0LA_1RE0RD_1LC1RF_0RG1LG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_01 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD---_1LE0RG_1LF0RA_0RG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD---_1RE0LG_1RF0LA_0LG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LG1LD_1LE1RE_1LF0RA_1LB0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RG1RD_1RE1LE_1RF0LA_1RB0LC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_0LD1RF_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_0RD1LF_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0LD_1LE0LA_1RA0LF_0LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LC0RD_1RE0RA_1LA0RF_0RC0RG_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE0RA_0RF0LC_---1RA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE0LA_0LF0RC_---1LA_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LA0LF_1RA0LB_1LG1LD_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1RA0RF_1LA0RB_1RG1RD_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_1LD1RA_1LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_1RD1LA_1RB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6039_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LC1LG_1LF0LE_---0RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RC1RG_1RF0RE_---0LB_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LD_1LE1LF_1RB0RA_1LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RD_1RE1RF_1LB0LA_1RG0RC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LG0LD_1LE0RA_0RF0LC_---1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RG0RD_1RE0LA_0LF0RC_---1LA_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RE0LD_1LC1LD_1RA0RF_1LE0RG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LE0RD_1RC1RD_1LA0LF_1RE0LG_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_12 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LD1RD_1LE0RF_1LB1RA_0RE0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RG_1RD1LD_1RE0LF_1RB1LA_0LE0LD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_13 : ~halts (TM_from_str "1RB1RF_0RC---_1LC0LD_0RE0LG_1RF1RA_1RC0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RC0RD_0LE0RG_1LF1LA_1LC0LG_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_14 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE1LD_1LB0LG_---0RF_1RG0RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LE1RD_1RB0RG_---0LF_1LG0LA_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_15 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD1LC_1LE0RG_1RA---_1RA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD1RC_1RE0LG_1LA---_1LA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_16 : ~halts (TM_from_str "1RB1RF_1LC1LC_0RD1LD_1LE0RG_0RF0LD_---1RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0LD1RD_1RE0LG_0LF0RD_---1LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_17 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0RB_1LE1LG_---0RA_0RB0LC_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RD0LB_1RE1RG_---0LA_0LB0RC_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_18 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RE1LE_0RA0LF_1RB0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LE1RE_0LA0RF_1LB0RG_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_19 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LF_1LC0RE_1LA1RE_1LG0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RF_1RC0LE_1RA1LE_1RG0LC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_20 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD1LA_1RB1RE_0LF0LB_0LC1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_21 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1LC_0RE0LB_0RF0RE_1LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD1RC_0LE0RB_0LF0LE_1RA0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_22 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1LE_0LD1LA_1LF1RD_1LE1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1RE_0RD1RA_1RF1LD_1RE1RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_23 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RA0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6039_24 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1LD_1LE1RA_---0LF_1LC1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1RD_1RE1LA_---0RF_1RC1RG_1RF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
