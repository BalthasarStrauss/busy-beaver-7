(* CTL7D_1631.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1631) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_00 : ~halts (TM_from_str "1RB0LD_1LB1RC_---0RD_1RE0LE_1RF1LA_1LG0LC_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1LC_---0LD_1LE0RE_1LF1RA_1RG0RC_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_01 : ~halts (TM_from_str "1RB0LD_1LC---_0LA0LD_1RE0RG_0RF0RG_0RB1RE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RA0RD_1LE0LG_0LF0LG_0LB1LE_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_02 : ~halts (TM_from_str "1RB0LD_1LC---_1LG0LD_1RE0LE_0RF1LA_1LC0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RG0RD_1LE0RE_0LF1RA_1RC0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_03 : ~halts (TM_from_str "1RB0LD_1LC---_1LG0LD_1RE0LE_0RF1LA_1LC1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RG0RD_1LE0RE_0LF1RA_1RC1LE_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_04 : ~halts (TM_from_str "1RB0LD_1LC---_1RA1LD_0LE1LE_0RF0LG_1LB1RE_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LA1RD_0RE1RE_0LF0RG_1RB1LE_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RE0LD_1LB1LA_0RG1RF_---0RE_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LE0RD_1RB1RA_0LG1LF_---0LE_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_06 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RE1RD_---1LE_0LB1LF_0RG1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_0LE1LD_---1RE_0RB1RF_0LG1RG_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_1LA1RC_1RB0RF_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD0RC_1RA1LC_1LB0LF_0LD1LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG0RA_1LE0LF_1LA1LE_0RB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG0LA_1RE0RF_1RA1RE_0LB1RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD0LB_1RE0LG_0RA1RF_---0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD0RB_1LE0RG_0LA1LF_---0LG_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD1RC_1RB1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD1LC_1LB1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_11 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE0LD_1LE0LG_1RF1LE_1LB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE0RD_1RE0RG_1LF1RE_1RB0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_12 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RD0LB_0RE0RC_1LF1RA_0LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_1LD0RB_0LE0LC_1RF1LA_0RC1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_13 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LG0RD_---0RE_0LF0LB_0RB1LC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0RG0LD_---0LE_0RF0RB_0LB1RC_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_14 : ~halts (TM_from_str "1RB0LD_1RC---_0LC0RD_1RE0LE_1RF1LA_1LG0LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RC0LD_1LE0RE_1LF1RA_1RG0RC_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_15 : ~halts (TM_from_str "1RB0LD_1RC---_0LD0LG_0RF1RE_1LF0RA_1RD1LC_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RD0RG_0LF1LE_1RF0LA_1LD1RC_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_16 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RG_1RE0LA_1RF1LG_1RC1RB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LG_1LE0RA_1LF1RG_1LC1LB_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_17 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_0RA1LE_0LF1LG_0RD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_0LA1RE_0RF1RG_0LD0RE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_18 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LD1RA_---1LE_1RG0LF_0LB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_0RD1LA_---1RE_1LG0RF_0RB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_19 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RE_1LB0LE_1RD0RF_1RG---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LE_1RB0RE_1LD0LF_1LG---_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_20 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RG_1LA0LA_1LA1RF_0RA---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LG_1RA0RA_1RA1LF_0LA---_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_21 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RG_1LA0LA_1RA1RF_0RA---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LG_1RA0RA_1LA1LF_0LA---_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_22 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RB_1LE0RD_1LA---_1RC0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD0LB_1RE0LD_1RA---_1LC0RG_1RF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RA_1RE1LA_1LC0RG_1RC1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LA_1LE1RA_1RC0LG_1LC1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1631_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF0RG_1RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF0LG_1LA0RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
