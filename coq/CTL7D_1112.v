(* CTL7D_1112.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1112) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_00 : ~halts (TM_from_str "1RB1LE_0RC1RC_0RD1RB_1LE0LA_0LF0LG_0LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_0LD1LB_1RE0RA_0RF0RG_0RA0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_01 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RF_0RA1LG_1LA---_1LA0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LF_0LA1RG_1RA---_1RA0LD_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_02 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD1RC_1LA0RG_0LF0LG_1LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD1LC_1RA0LG_0RF0RG_1RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_03 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD1RG_0LA1LE_0RF0RA_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD1LG_0RA1RE_0LF0LA_1LA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_04 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RB_1LA1LD_0LF1LG_0LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LB_1RA1RD_0RF1RG_0RD1LF_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_05 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RB_1LA1LF_0LF1LG_0RA1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LB_1RA1RF_0RF1RG_0LA1RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1112_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD0RF_1LE0RE_1RA0LE_1LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD0LF_1RE0LE_1LA0RE_1RG0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD1RG_0LA1RF_1LA1LD_1RE0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD1LG_0RA1LF_1RA1RD_1LE0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA0RB_1LF0LC_0LG0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA0LB_1RF0RC_0RG0RE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA0RB_1LF0LC_1LG0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA0LB_1RF0RC_1RG0RE_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0LA_0RE1RG_1LC0RF_---1RC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA0RA_0LE1LG_1RC0LF_---1LC_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_0LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_0LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_15 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_16 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC1RF_0LB0RF_1LG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC1LF_0RB0LF_1RG0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_17 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LC0RF_1LA0LA_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1RC0LF_1RA0RA_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_18 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LC0RG_0RF0LA_---1LC_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1RC0LG_0LF0RA_---1RC_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_19 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1RC0RF_1LA0LA_0RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1LC0LF_1RA0RA_0LG1LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_20 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LA_0LE0RF_1RF0LC_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RA_0RE0LF_1LF0RC_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_21 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LF_1LA0RE_0RC0LC_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RF_1RA0LE_0LC0RC_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_22 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RE_0LA1RB_1RD0LF_1LD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LE_0RA1LB_1LD0RF_1RD0RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_23 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RE_0LA1RB_1RD0LF_1LD1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LE_0RA1LB_1LD0RF_1RD1RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1112_24 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RE_0LA1RB_1RD0LF_1LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LE_0RA1LB_1LD0RF_1RD1RG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
