(* CTL7D_1722.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1722) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_00 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RF_1LE1LE_1LF0LD_0LA1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LF_1RE1RE_1RF0RD_0RA1LG_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RD_0LE0RA_1LA1LD_1LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0LD_0RE0LA_1RA1RD_1RG---_1LG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_02 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_1LE1LA_0LA0RF_1LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LC_1RE1RA_0RA0LF_1RG0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_03 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LC_0LE---_1LA1RE_0LC1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD0RC_0RE---_1RA1LE_0RC1RG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD---_1LE0RC_1LF0LD_1RG0LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD---_1RE0LC_1RF0RD_1LG0RF_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_05 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD0RF_1LE0RD_0LF1LB_0LA1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_1LD0LF_1RE0LD_0RF1RB_0RA1RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_1RE---_0LF1LF_1LA1LE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_1LE---_0RF1RF_1RA1RE_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_07 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RE0LD_1LC0LF_1RA0RC_1LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_1LE0RD_1RC0RF_1LA0LC_1RG1RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_08 : ~halts (TM_from_str "1RB1LF_1LC---_1LE0LD_1RE0LG_0RF0LF_1LB0RD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RE0RD_1LE0RG_0LF0RF_1RB0LD_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_09 : ~halts (TM_from_str "1RB1LF_1LC---_1RA0LD_1RE0LG_0RF0LF_1LB0RD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LA0RD_1LE0RG_0LF0RF_1RB0LD_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_10 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RA1LD_0RB1LC_0LC0RC_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LA1RD_0LB1RC_0RC0LC_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1LE1RA_1RF0LG_0LF0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RC_1RE1LA_1LF0RG_0RF0LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RD0LC_1RE---_0RF1RA_0LB1RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LD0RC_1LE---_0LF1LA_0RB1LG_1LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD1RD_1RB1LE_1RA1LD_---0LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RD1LD_1LB1RE_1LA1RD_---0RG_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_---0RD_1RA0LE_1LD0LG_1RC0LD_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_---0LD_1LA0RE_1RD0RG_1LC0RD_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_0LE---_1LA1RE_0LF1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_0RE---_1RA1LE_0RF1RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_16 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_0RD1LA_1RC1RG_0LD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0RD_0LD1RA_1LC1LG_0RD1RC_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_17 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LA_1RB0RD_1LG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RA_1LB0LD_1RG1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_1RB1LC_1LA1RD_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_1LB1RC_1RA1LD_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_0LB---_1LA1RE_1LC1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD0RC_0RB---_1RA1LE_1RC1RG_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_20 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA0LD_0RE0LE_1LD0LB_1RG---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0LA0RD_0LE0RE_1RD0RB_1LG---_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_21 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE1LD_1LA1LE_1RG1RA_1LB0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE1RD_1RA1RE_1LG1LA_1RB0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_22 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LA_1LD0RE_1LC1RA_0LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA1RA_1RD0LE_1RC1LA_0RG1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_23 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LC_1RF0RG_1LE1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1RC_1LF0LG_1RE1RG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1722_24 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RE1LD_0LC1LA_0RB1LD_0RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1LE1RD_0RC1RA_0LB1RD_0LG0LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
