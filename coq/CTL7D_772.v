(* CTL7D_772.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 772) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_00 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LA1RD_0RF1LE_---1LA_1LC1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0RA1LD_0LF1RE_---1RA_1RC1LD_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_02 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RG1LD_0LE1LF_1RA1LD_0RB1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0LG1RD_0RE1RF_1LA1RD_0LB1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LF_1RE1RC_0RB0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LA0RD_0RE0RF_1LE1LC_0LB0RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RD0LC_1LE1RF_1RA0LE_0LA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LD0RC_1RE1LF_1LA0RE_0RA1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_05 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_0LC0LA_1LF1RF_0RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_0RC0RA_1RF1LF_0LA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_06 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_0LC1LC_1RF0LE_1LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_0RC1RC_1LF0RE_1RG---_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LB1LB_---1RF_1RA0RF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_1RB1RB_---1LF_1LA0LF_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1RA0LF_1RD1RE_1LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_1LA0RF_1LD1LE_1RD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_0RE0LF_0LB1RA_0LE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0RD_0LE0RF_0RB1LA_0RE0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_10 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_0RE1LD_1LC0LA_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0RD_0LE1RD_1RC0RA_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_11 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF1LD_0LE0RE_1LA1LB_---0RA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF1RD_0RE0LE_1RA1RB_---0LA_0RB1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RG1RD_0RA1LE_---0LF_0LB0LA_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LG1LD_0LA1RE_---0RF_0RB0RA_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RE0LE_1RF1LC_0LA0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1LE0RE_1LF1RC_0RA0RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1LA_0LA1RE_0RF0LB_1LD1RE_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---1RA_0RA1LE_0LF0RB_1RD1LE_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_15 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1LA_1LF1RE_0RD1LC_0LA---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---1RA_1RF1LE_0LD1RC_0RA---_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_16 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1LD_0LE1RF_1RA1LB_0LC0RE_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---1RD_0RE1LF_1LA1RB_0RC0LE_1LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_17 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD0LC_1RE0LE_0RF0RB_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD0RC_1LE0RE_0LF0LB_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_18 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1LD_1RE0LC_0RD0RF_1RA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD1RD_1LE0RC_0LD0LF_1LA1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_19 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1RD_1RF0LE_1LB0RE_0RA1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD1LD_1LF0RE_1RB0LE_0LA1LB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_20 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1LA0LC_1RE0RF_1RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RE0RD_1RA0RC_1LE0LF_1LA1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_21 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RD0RC_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_22 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0RC_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RD0LC_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_23 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD1LA_1RC0LE_1LF---_1LD1LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RD1RA_1LC0RE_1RF---_1RD1RF_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_772_24 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF1LA_0LF1RE_1RC0LE_0RA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RF1RA_0RF1LE_1LC0RE_0LA1RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
