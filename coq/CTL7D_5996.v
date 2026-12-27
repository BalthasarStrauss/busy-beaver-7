(* CTL7D_5996.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5996) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_00 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RC_1LE1LA_0RD1LD_0LG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1LC_1RE1RA_0LD1RD_0RG0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_01 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LE0RD_1LA0RF_0RA1LD_1RG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RE0LD_1RA0LF_0LA1RD_1LG0RB_0LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_02 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LB_1RE0RG_1LA1RD_0RB1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RB_1LE0LG_1RA1LD_0LB1RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_03 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RG_1LE1LA_1LA0LD_0RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LG_1RE1RA_1RA0RD_0LA0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_04 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1LC_0LE0RA_1LF0LC_0RA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1RC_0RE0LA_1RF0RC_0LA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_05 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1LC_0LE0RF_1LA1LC_---1LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1RC_0RE0LF_1RA1RC_---1RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_06 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD---_0LD1RA_1LA1RG_0LF0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD---_0RD1LA_1RA1LG_0RF0RE_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RF_0RF1RB_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LF_0LF1LB_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG1RE_1RD0LA_0RE1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG1LE_1LD0RA_0LE1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_0RD1LA_1RA1RA_0LE1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG0RD_0LD1RA_1LA1LA_0RE1RC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LB0LD_1LA0RC_0RC1RE_0RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RB0RD_1RA0LC_0LC1LE_0LA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1LA---_0RB1LA_1LG0LE_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0LC_1RA---_0LB1RA_1RG0RE_1RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_0RB0LD_0RA1RE_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_0LB0RD_0LA1LE_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_0RD1LA_1RA1RF_1RB0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_0LD1RA_1LA1LF_1LB0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_0RD1LA_1RA1RC_0LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB0RD_0LD1RA_1LA1LC_0RE1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LF_1RB0RE_0LC1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RF_1LB0LE_0RC1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_16 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RF_0RD0LG_0LC1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LF_0LD0RG_0RC1RE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_17 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LE_0RB0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RE_0LB0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_18 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_1LC1LE_0RF0LG_---0RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_1RC1RE_0LF0RG_---0LA_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_19 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_---0RB_0RF0LC_1RC1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0LD_---0LB_0LF0RC_1LC1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_20 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LG1RD_---1RE_1LF1RA_1LC0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0RG1LD_---1LE_1RF1LA_1RC0RA_0LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_21 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RG1LA_0RG0LE_---1LA_0LD0LB_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LG1RA_0LG0RE_---1RA_0RD0RB_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_22 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD---_1LE0RD_1LG0LB_0RC1LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD---_1RE0LD_1RG0RB_0LC1RC_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD---_0RE1LD_1LF1LE_1LG1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD---_0LE1RD_1RF1RE_1RG1LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5996_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_1LE0LD_1LB1LF_1RG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LB_1RE0RD_1RB1RF_1LG0RA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
