(* CTL7D_463.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 463) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_00 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_1RE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_01 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_02 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_03 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_04 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_0LF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_05 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_06 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_07 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_08 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LG_---1LE_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RG_---1RE_1LG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_09 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0RF1LF_---1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0LF1RF_---1RG_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_10 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LG_0LA1LF_---1LD_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RG_0RA1RF_---1RD_0LE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_11 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LG_0LA1LF_---1LD_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RG_0RA1RF_---1RD_1LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_12 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE1LG_0LA---_0RE1LD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE1RG_0RA---_0LE1RD_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_13 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE1LG_0LA0LA_---1LD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE1RG_0RA0RA_---1RD_0LE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_14 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE1LG_0LA0LG_---1LD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE1RG_0RA0RG_---1RD_0LE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_15 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD1RG_1LE1LF_0LA1LE_---0LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD1LG_1RE1RF_0RA1RE_---0RD_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_16 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LA_1RE1RG_1RF1RC_1LC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RA_1LE1LG_1LF1LC_1RC0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_17 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0RE_1LE1RG_---1RA_0LB1LF_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0LE_1RE1LG_---1LA_0RB1RF_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_18 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0RE_1LE1RG_0RA0LA_1RA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0LE_1RE1LG_0LA0RA_1LA0RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_19 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0RG_1RE1RE_1LA0LG_0LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0LG_1LE1LE_1RA0RG_0RB1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_20 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0RG_1RE1RE_1LA1RB_0LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0LG_1LE1LE_1RA1LB_0RB1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_21 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1LB_1LC1RE_0LA0RD_0LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD1RB_1RC1LE_0RA0LD_0RG0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_22 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1RG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_23 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1LG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_463_24 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LG_1LE0RA_0LA0LD_---1LG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0RG_1RE0LA_0RA0RD_---1RG_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
