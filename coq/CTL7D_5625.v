(* CTL7D_5625.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5625) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_00 : ~halts (TM_from_str "1RB0LB_0RC0RB_1RD0RB_1LE0LG_1LC1LF_0LF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1LD0LB_1RE0RG_1RC1RF_0RF1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1RC_1LE0RC_1LB---_1LG0LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD1LC_1RE0LC_1RB---_1RG0RA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LE0RD_0RF1RA_0RD0LF_0LB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0RE0LD_0LF1LA_0LD0RF_0RB1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_03 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RE1LD_0LC1RA_1LF0RE_1LG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1LE1RD_0RC1LA_1RF0LE_1RG1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_04 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RE0RD_1RE1RC_1LA1RD_0LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LE0LD_1LE1LC_1RA1LD_0RG0RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_05 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RF1RD_1RE0RD_1LA1RC_0RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1LF1LD_1LE0LD_1RA1LC_0LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_06 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LE0RD_0LG0RB_1LF---_0RG1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0RE0LD_0RG0LB_1RF---_0LG1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_07 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LE0RD_1LF0RB_0LD1RA_0RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RE0LD_1RF0LB_0RD1LA_0LC1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_08 : ~halts (TM_from_str "1RB0LB_1RC---_0RD0LD_1LE0RF_1LF0LA_0RC0RG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD0RD_1RE0LF_1RF0RA_0LC0LG_0RG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_09 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RF_1LC1LE_0LC1LE_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LF_1RC1RE_0RC1RE_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_10 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD0RE_0LC0LB_1LF0LB_1LA---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD0LE_0RC0RB_1RF0RB_1RA---_1RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_11 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD1RC_1RG1LB_1LF0LD_1LA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD1LC_1LG1RB_1RF0RD_1RA0LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_12 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LF1LD_1LE1LG_0RA---_1RG0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0RF1RD_1RE1RG_0LA---_1LG0LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LF_1LE0LG_0RB1LF_0RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RF_1RE0RG_0LB1RF_0LD---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LG_0RB1LF_0RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RG_0LB1RF_0LD---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_15 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1LG_0LD1RE_1RC1RF_1LB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_1RA1RG_0RD1LE_1LC1LF_1RB0LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_1RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_17 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RE_1LE1LE_1RF1LG_1LC1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LE_1RE1RE_1LF1RG_1RC1LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_18 : ~halts (TM_from_str "1RB0LC_1LC---_0RE0LD_1RC1RF_1RA1RE_1LF0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE0RD_1LC1LF_1LA1LE_1RF0RG_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_19 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE1LD_0RB1RF_1RB1LG_0LE0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE1RD_0LB1LF_1LB1RG_0RE0RF_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_20 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RA1RD_---1RE_1LF0RE_1LG1LB_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0LA1LD_---1LE_1RF0LE_1RG1RB_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RG_1LA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LG_1RA1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_22 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG0LD_1LE1LA_0RD1LD_1RD1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG0RD_1RE1RA_0LD1RD_1LD1LF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_23 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE0LD_0RE1LG_0RF---_1RA0RD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE0RD_0LE1RG_0LF---_1LA0LD_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5625_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RD0RE_1LF0RG_0LG---_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LD0LE_1RF0LG_0RG---_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
