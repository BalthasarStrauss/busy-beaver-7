(* CTL7D_499.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 499) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_00 : ~halts (TM_from_str "1RB0LG_1LC1LA_---0LD_1RE1LD_1LF0RD_1LA1LF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_---0RD_1LE1RD_1RF0LD_1RA1RF_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_01 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_02 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_0RE---_1LF1RE_0RC1LB_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_0LE---_1RF1LE_0LC1RB_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_03 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_1RD0RE_1LF1RE_1LC1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_1LD0LE_1RF1LE_1RC1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_04 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LE0RD_0RF1RC_0LA0LC_1LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RE0LD_0LF1LC_0RA0RC_1RA0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_05 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_06 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA0RD_0LE1LD_1RF1LA_0RC0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RA0LD_0RE1RD_1LF1RA_0LC0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_08 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD0LB_1RA1RE_1RF1LE_---1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD0RB_1LA1LE_1LF1RE_---1LG_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_09 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD1LA_1RF1RE_1LC0RC_1RA---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD1RA_1LF1LE_1RC0LC_1LA---_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_10 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RA0LA_0LB0RF_---0RC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LA0RA_0RB0LF_---0LC_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_11 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1LA1LC_1LB0LE_1RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1RA1RC_1RB0RE_1LB0LC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_12 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0RD_1RC1LA_---0LD_1LD1RC_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0LD_1LC1RA_---0RD_1RD1LC_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_13 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RA1RD_1RE1LD_0LB0RC_---1LA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0LA1LD_1LE1RD_0RB0LC_---1RA_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_14 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RE1RD_---0RE_1LA1RG_1LG0LB_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0LE1LD_---0LE_1RA1LG_1RG0RB_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_15 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0LC_1RD1RE_1LF0RD_---0LA_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD0RC_1LD1LE_1RF0LD_---0RA_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_16 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RE1RD_1LG0LE_1LB0RC_1RA---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LE1LD_1RG0RE_1RB0LC_1LA---_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_17 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RE1RD_1RB0RC_1LF0LF_0LA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LE1LD_1LB0LC_1RF0RF_0RA1RE_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_18 : ~halts (TM_from_str "1RB0LG_1LC1LG_1LD0LC_0RE0RG_---1RF_1RA0RE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1RD0RC_0LE0LG_---1LF_1LA0LE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_19 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RB0RD_1LE1RD_1LF1RC_0LC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1LB0LD_1RE1LD_1RF1LC_0RC1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_20 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RD0LB_1LE0RE_0RC1LF_0LA---_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1LD0RB_1RE0LE_0LC1RF_0RA---_0RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_21 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RD0LC_1RE1RF_1LA0RF_1RC0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1LD0RC_1LE1LF_1RA0LF_1LC0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LA1LD_1RE1LF_0RD0LB_0RE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RA1RD_1LE1RF_0LD0RB_0LE0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LA1LD_1RE1LF_0RE0LB_0RE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RA1RD_1LE1RF_0LE0RB_0LE0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_499_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF0LD_0LE1RC_1RD1LA_0LE1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF0RD_0RE1LC_1LD1RA_0RE1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
