(* CTL7D_255.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 255) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_00 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD0LG_0RE1RF_1LA0LE_1RE1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1RD0RG_0LE1LF_1RA0RE_1LE1LD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_01 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0LB_1LA0RE_1RB0RF_0LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0RB_1RA0LE_1LB0LF_0RB1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_02 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0LB_1LA0RE_1RB0RF_1LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0RB_1RA0LE_1LB0LF_1RB1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_03 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0LB_1LA0RE_1RB0RF_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0RB_1RA0LE_1LB0LF_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1LG_0RE1LA_1LF0RD_1LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD1RG_0LE1RA_1RF0LD_1RD0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LD_1LA0LE_1RF1LC_0RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0RD_1RA0RE_1LF1RC_0LB1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LC_1LA0RA_1RF1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RC_1RA0LA_1LF1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_0LE1RG_1LA0RD_1RA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD0RF_0RE1LG_1RA0LD_1LA1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_1LA1LD_0RE1RF_0RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RD_1RA1RD_0LE1LF_0LG1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_09 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_255_10 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_11 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RG_0LE1LF_1LF0RC_1RB0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD0LG_0RE1RF_1RF0LC_1LB0LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_12 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LC_0LE0LD_1RE0RF_0LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RC_0RE0RD_1LE0LF_0RG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD---_1LE1LD_1LA1LF_0RA1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD---_1RE1RD_1RA1RF_0LA1LG_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_14 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LE_1RA1LA_0RB0LF_1RC---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1RE_1LA1RA_0LB0RF_1LC---_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_15 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_0LE---_1RB0LF_1RA0LE_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_0RE---_1LB0RF_1LA0RE_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_16 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0RC_1RE0LA_0RF0RE_1RG0LB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0RD0LC_1LE0RA_0LF0LE_1LG0RB_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_17 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LF_0LE1LE_1RF0RC_1RG1LA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RF_0RE1RE_1LF0LC_1LG1RA_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_18 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LA_0RE1LC_1LC1RF_0RE1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RA_0LE1RC_1RC1LF_0LE1LG_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_19 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LA_0RE1LE_0LA1LF_1RG1RA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RA_0LE1RE_0RA1RF_1LG1LA_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_20 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LC_0RE0LA_1LE1RF_1RG0RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD1RC_0LE0RA_1RE1LF_1LG0LE_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_21 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LD_1LE0RE_1RF0LG_1RD0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD1RD_1RE0LE_1LF0RG_1LD0LE_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_22 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_1RE0LA_0RG1LF_0RC1RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_1LE0RA_0LG1RF_0LC1LF_1RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_23 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_1RE0LA_0RG1RF_0RC1RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_1LE0RA_0LG1LF_0LC1LF_1RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_24 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
