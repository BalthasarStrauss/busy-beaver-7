(* CTL7D_5701.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5701) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_00 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LB_1RF1LE_0LB0LE_1LB0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RB_1LF1RE_0RB0RE_1RB0LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RB1LD_1RE0LC_---0LF_1RB0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LB1RD_1LE0RC_---0RF_1LB0RG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LG0LD_1LA0RA_1LB1RF_1RE0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RG0RD_1RA0LA_1RB1LF_1LE0LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_---1LD_1LE1RB_0LF1LB_0RA0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_---1RD_1RE1LB_0RF1RB_0LA0RG_0RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_04 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD1RD_0LA1RE_0RF1RC_0RG1RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5701_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1RA_1LC1RC_0RD0LF_0RD0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1LA_1RC1LC_0LD0RF_0LD0RA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_06 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE---_1LB1RE_1LB1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RC0RA_0LE---_1RB1LE_1RB1RG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_07 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD1RF_0LE1LD_0RB1LE_---0RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD1LF_0RE1RD_0LB1RE_---0LC_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_08 : ~halts (TM_from_str "1RB0RE_0LB1RC_1RD---_1RE0RG_1LF0RD_1LF0LB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1LC_1LD---_1LE0LG_1RF0LD_1RF0RB_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_09 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LC_0RA1LG_1RF1RC_1LA0RG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RC_0LA1RG_1LF1LC_1RA0LG_1LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_10 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1LC_0RA0LA_1RA0LC_0LC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1RC_0LA0RA_1LA0RC_0RC1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_11 : ~halts (TM_from_str "1RB0RE_0LC1LD_1RD1LC_1RE0LB_1RA1LF_0RA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_1LD1RC_1LE0RB_1LA1RF_0LA1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_12 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LA1LD_0RB1LC_0RF0LE_1LB1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RA1RD_0LB1RC_0LF0RE_1RB1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_13 : ~halts (TM_from_str "1RB0RE_0RC---_0RD1LA_1LE1RD_0RE1LF_1LC0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD1RA_1RE1LD_0LE1RF_1RC0RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_14 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RF1LG_1LB0RE_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LC_0RA1RF_0LF1RG_1RB0LE_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_15 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD1LG_0LD1RA_1LF0RB_1LE1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD1RG_0RD1LA_1RF0LB_1RE1LC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_16 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_1RC0RA_0RB1RE_1LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_1LC0LA_0LB1LE_1RG1RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_17 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD0LB_1LE1LA_1RF0RE_1LD1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD0RB_1RE1RA_1LF0LE_1RD1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA1LD_1LE1RG_0RF0LC_---1RD_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA1RD_1RE1LG_0LF0RC_---1LD_1LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_19 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_0LE0LC_1RA0LB_0LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0LA1RD_0RE0RC_1LA0RB_0RB1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_20 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD1LD_1RA1LC_1RF0RD_0RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD1RD_1LA1RC_1LF0LD_0LA0RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1RA0LF_1LG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RE_1LA0RF_1RG0RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LG_1LF0LG_0RB---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RG_1RF0RG_0LB---_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LB1LF_1LA0RE_1LE0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE0RD_1RB1RF_1RA0LE_1RE0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5701_24 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD0LC_1RA0RE_1LF1RE_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LD0RC_1LA0LE_1RF1LE_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
