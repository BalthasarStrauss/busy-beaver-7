(* CTL7D_076.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 76) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LG_---0LE_1LA1LE_1RG0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RG_---0RE_1RA1RE_1LG0RD_1LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RE1LD_0RD1LA_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LE1RD_0LD1RA_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RE1LD_1RE1LA_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LE1RD_1LE1RA_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LG1LE_0RA1LF_0LE0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_0RG1RE_0LA1RF_0RE0RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LG1LE_0RA1LF_0LE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RG1RE_0LA1RF_0RE0RC_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LG1LE_0RA1LF_0LE0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RG1RE_0LA1RF_0RE0RC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LG1LE_0RA1LF_0LE0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RG1RE_0LA1RF_0RE0RC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1RC1LE_0RA1LF_0LE0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1LC1RE_0LA1RF_0RE0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1RD_0RA1LE_0LA1LC_1LG---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD1LD_0LA1RE_0RA1RC_1RG---_1RG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_0LA0LC_1LC0RA_1LG---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RA0RC_1RC0LA_1RG---_1RD1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RE_1LF1LC_0RG1LF_0LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LE_1RF1RC_0LG1RF_0RA0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RE_1LE1LA_0LA1LE_---1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LE_1RE1RA_0RA1RE_---1RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_12 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0RD_1LE0RF_1LA---_0LG0LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0LD_1RE0LF_1RA---_0RG0RF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1LA_1LE0RF_1LA---_0LG0LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD1RA_1RE0LF_1RA---_0RG0RF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RE_1RG1LE_0LA0RA_1LB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0LE_1LG1RE_0RA0LA_1RB1RF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_15 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RG_1RE1LD_0LA1LB_---1LE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LG_1LE1RD_0RA1RB_---1RE_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_16 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RG_1RE1LD_0LA1LB_---1LE_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LG_1LE1RD_0RA1RB_---1RE_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_17 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1LF_1RE0RG_1RF---_1LA1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1RF_1LE0LG_1LF---_1RA1RC_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_18 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RE_1RF0LC_1LA---_0RE0LC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1LE_1LF0RC_1RA---_0LE0RC_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_19 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_20 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_21 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LF_0LA0LE_1RE1LD_1LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0RF_0RA0RE_1LE1RD_1RC0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RG_1RE1RB_1RF0LA_1LG---_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LG_1LE1LB_1LF0RA_1RG---_1RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RG_1RE1RB_1RF0LA_1LG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LG_1LE1LB_1LF0RA_1RG---_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_076_24 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0RE_1LE1RG_---1RA_0LB1LF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0LE_1RE1LG_---1LA_0RB1RF_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
