(* CTL7D_2874.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2874) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_00 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RA1LD_1RE0LC_---1LF_1RC0RD_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LA1RD_1LE0RC_---1RF_1LC0LD_1LF0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_---1LD_0LE0LE_1LA1RB_1LF0RE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---1RD_0RE0RE_1RA1LB_1RF0LE_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LG1LD_1RE1LF_---0RB_0RC0LE_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RG1RD_1LE1RF_---0LB_0LC0RE_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_03 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD0RB_1LE1RB_1LF0LE_0LA0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1LD0LB_1RE1LB_1RF0RE_0RA0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_04 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_1LE0RD_1LF1LB_1LD1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1LD---_1RE0LD_1RF1RB_1RD1RG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_05 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RC_1LE0RB_1RC1LF_0LA1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LC_1RE0LB_1LC1RF_0RA1RB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_06 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD1RB_0RE0LA_1LE0RF_---1RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD1LB_0LE0RA_1RE0LF_---1LA_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_07 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RD_1LD1RE_1RC1LF_---0LA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LD_1RD1LE_1LC1RF_---0RA_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_08 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RF_---1LB_0LA0LD_1LA0RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LF_---1RB_0RA0RD_1RA0LG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_09 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RD_1LE0RE_0LB0LA_---1RE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LD_1RE0LE_0RB0RA_---1LE_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_10 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RF_1RE0LG_1LB0RG_0LA---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LF_1LE0RG_1RB0LG_0RA---_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_11 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1RF0RC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1LE_1LF0LC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_12 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RF1RD_1RE0RA_0RC0LE_1LE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LF1LD_1LE0LA_0LC0RE_1RE1RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_13 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_0LE0LF_1LA---_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_0RE0RF_1RA---_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_14 : ~halts (TM_from_str "1RB1RA_0RC0LD_1RD0LG_1LE1LD_1RF1LA_0LG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1LD0RG_1RE1RD_1LF1RA_0RG1LC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_15 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD---_0RE0RA_1LF1LE_0LG1LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD---_0LE0LA_1RF1RE_0RG1RF_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_16 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RF_1LE1LF_0RA0LD_0LD1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LF_1RE1RF_0LA0RD_0RD1LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_17 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0RA_1LE1LF_1RC0LD_1LG0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0LA_1RE1RF_1LC0RD_1RG0LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_18 : ~halts (TM_from_str "1RB1RA_0RC1RC_0LD0RF_0LE0LC_1LF1RE_1LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LC_0RD0LF_0RE0RC_1RF1LE_1RG1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_19 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LD1LB_1LE0LB_0RA---_0RE0LG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1RD1RB_1RE0RB_0LA---_0LE0RG_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2874_20 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD1LD_1LE1LG_1LF0LB_1RA1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD1RD_1RE1RG_1RF0RB_1LA1LC_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_1RA1LC_1LD1LF_0LG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_1LA1RC_1RD1RF_0RG1RE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1RA0LF_0RC1RG_1RD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1LA0RF_0LC1LG_1LD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_0RF1RG_0LC0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_0LF1LG_0RC0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2874_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1LA1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
