(* CTL7D_2091.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2091) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_00 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LF0LD_1RE---_0RC0RB_1LF0LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RF0RD_1LE---_0LC0LB_1RF0RA_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_01 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_0LB0LG_0RA0RF_0RC---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1LE0RD_0RB0RG_0LA0LF_0LC---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_02 : ~halts (TM_from_str "1RB1RG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_03 : ~halts (TM_from_str "1RB1RG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_04 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_0RE1RA_0RF1LG_---1RD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_0LE1LA_0LF1RG_---1LD_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_05 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_0RE1RA_1RF1LG_---1RD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_0LE1LA_1LF1RG_---1LD_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_0RE1RA_1RF1LG_---1RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_0LE1LA_1LF1RG_---1LG_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RD0LB_1LB1RE_0RF1RA_---1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0LD0RB_1RB1LE_0LF1LA_---1RD_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_08 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RD0LB_1LB1RE_0RF1RA_---1LD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0LD0RB_1RB1LE_0LF1LA_---1RD_1RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_09 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD0LB_---1RE_0RF1RA_---1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1LD0RB_---1LE_0LF1LA_---1RG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_10 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD0LB_1LB1RE_0RF1RA_---1LD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1LD0RB_1RB1LE_0LF1LA_---1RD_1RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_11 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF0RD_1LD0LE_1LB1LC_---0LA_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1LF0LD_1RD0RE_1RB1RC_---0RA_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_---0LD_1RE0RA_1LF0RF_1LD0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_---0RD_1LE0LA_1RF0LF_1RD0RF_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_---0RD_1RF1LE_0LD1LB_1RA1RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_---0LD_1LF1RE_0RD1RB_1LA1LA_1RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_---0RD_1RF1LE_0LD1RB_1RA1RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_---0LD_1LF1RE_0RD1LB_1LA1LA_1RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_15 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LB_0RE1LF_1RF1RA_1LD0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RB_0LE1RF_1LF1LA_1RD0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LC_1RD0RE_1LA0RF_1RE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RC_1LD0LE_1RA0LF_1LE1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_17 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LC_1RD0RE_1RA1RF_---1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RC_1LD0LE_1LA1LF_---1RG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_18 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0RB_1RF0LE_0LC0LB_0RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0LB_1LF0RE_0RC0RB_0LA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RB_---1RE_1RG0LF_0LE1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1LB_---1LE_1LG0RF_0RE1RF_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_20 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_0RA0LC_1RF1RE_1RD0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_0LA0RC_1LF1LE_1LD0RB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_21 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_0RA0LD_1RF1RE_1RD0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_0LA0RD_1LF1LE_1LD0RB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_22 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_1LB0LE_1LF1RE_---0RA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_1RB0RE_1RF1LE_---0LA_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_1LB1LF_1LF1RE_---0RA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_1RB1RF_1RF1LE_---0LA_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2091_24 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_1LC0LD_1RA1RF_0RE1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_1RC0RD_1LA1LF_0LE1LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
