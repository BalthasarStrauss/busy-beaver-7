(* CTL7D_3182.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3182) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_00 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD0RC_0RE0LG_0LF0RG_1LF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD0LC_0LE0RG_0RF0LG_1RF1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3182_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD1RF_1LB1RG_0LF1LA_0LE---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD1LF_1RB1LG_0RF1RA_0RE---_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_02 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD1RE_0RF1LE_1RF0LF_1LB0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD1LE_0LF1RE_1LF0RF_1RB0LA_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RG_1RG0RE_0RF---_0LC0RC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LG_1LG0LE_0LF---_0RC0LC_1RA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_04 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RA_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LA_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_05 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RF_1LE1LD_0LF0LE_1RE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LF_1RE1RD_0RF0RE_1LE0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_06 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RD1LC_1LA0RE_1RC1RF_1RG1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LD1RC_1RA0LE_1LC1LF_1LG1LB_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_07 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_0RG0RF_0RC1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_0LG0LF_0LC1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RB_1LE0RC_1LA0LC_1LG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LB_1RE0LC_1RA0RC_1RG0RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_09 : ~halts (TM_from_str "1RB0LB_0RC1RB_0LD1RC_1LE1RG_0LA0LF_0RD0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_0RD1LC_1RE1LG_0RA0RF_0LD0RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_10 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LF_1RE1RB_1LF0RD_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD0RF_1LE1LB_1RF0LD_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_11 : ~halts (TM_from_str "1RB0LB_1LC0LA_0LD1LB_1RE1RF_1RF---_1RA0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0RD1RB_1LE1LF_1LF---_1LA0LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_12 : ~halts (TM_from_str "1RB0LB_1LC0LA_0LD1LB_1RE1RG_1LF---_1RB1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0RD1RB_1LE1LG_1RF---_1LB1LD_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RB_1LA0LE_1LB0RF_1RG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LB_1RA0RE_1RB0LF_1LG---_1LE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_14 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RF_1LA0LE_0RE0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LF_1RA0RE_0LE0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_15 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD1RF_0RE---_1LE0LA_1RB1LG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD1LF_0LE---_1RE0RA_1LB1RG_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_16 : ~halts (TM_from_str "1RB0LB_1RC0RB_0RD0RE_0LE0LF_1LA0RG_1LD0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LB_0LD0LE_0RE0RF_1RA0LG_1RD0RF_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_17 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_18 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD---_1LE1RG_1LF0LF_1RG0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD---_1RE1LG_1RF0RF_1LG0RE_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_19 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RD_1LB1RF_1LA0LA_0RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1LD_1RB1LF_1RA0RA_0LG0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_20 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD1RF_1RA0LE_0RC0LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD1LF_1LA0RE_0LC0RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_21 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1RF_1RA0LE_0RC0LD_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD1LF_1LA0RE_0LC0RD_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_22 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0LD_1LB0RF_0RD1LG_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RA0RD_1RB0LF_0LD1RG_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_23 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RG1LA_1RG1RE_---0RF_1RC0LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LG1RA_1LG1LE_---0LF_1LC0RB_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3182_24 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD0RB_0LE0LA_0RA1RF_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RD0LB_0RE0RA_0LA1LF_1RA1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
