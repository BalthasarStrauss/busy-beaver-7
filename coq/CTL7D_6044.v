(* CTL7D_6044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE0LF_0RF0RE_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE0RF_0LF0LE_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE0LF_1LF0RE_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE0RF_1RF0LE_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_0LG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LA1RA_0RG1RE_0RF1RC_0RG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0RA---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_0RF1RC_0LA---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RC_0LE1LA_0RA0LF_0RE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LC_0RE1RA_0LA0RF_0LE1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0LB1LE_1LG1LA_---0RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0RB1RE_1RG1RA_---0LC_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1LE0LA_0LF0RD_0RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1RE0RA_0RF0LD_0LA0LF_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RC_0RD1RE_1LB0RF_0LG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LC_0LD1LE_1RB0LF_0RG0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_08 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RC_0RD1RE_1LB0RF_1LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LC_0LD1LE_1RB0LF_1RG0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RE_1LB1LA_1LD1RE_0LG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RD0LE_1RB1RA_1RD1LE_0RG0LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RA_1LA1LE_0RC0LF_1LB1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RB0LA_1RA1RE_0LC0RF_1RB1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1RE---_0RB0LC_1RG0RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RA1LD_1LE---_0LB0RC_1LG0LC_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RA_0LA0LG_0RF1LG_0RF1LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LA_0RA0RG_0LF1RG_0LF1RD_1LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_13 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RF_1LA1RA_1LB0LD_1RG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LF_1RA1LA_1RB0RD_1LG---_0LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_14 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0RG_1RE0LA_1LF0RD_1LA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0LG_1LE0RA_1RF0LD_1RA1RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_15 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA1RF_0LD0RA_0LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA1LF_0RD0LA_0RA0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA0LE_0LD0RA_0LA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA0RE_0RD0LA_0RA1LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_17 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LA0RD_1RC1LD_0LF0LA_0LG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RA0LD_1LC1RD_0RF0RA_0RG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_18 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LB1RD_1LA1RC_0LF0RA_1RB0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RB1LD_1RA1LC_0RF0LA_1LB0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RG_1LA1RF_0LD0RA_0LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LG_1RA1LF_0RD0LA_0RA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_20 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RD1LB_0RA1RD_1LF0LC_1RC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_0LD1RB_0LA1LD_1RF0RC_1LC0RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_21 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LB_1RE1LF_1LD1RA_1LG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RB_1LE1RF_1RD1LA_1RG1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_22 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LE0RD_0RC1LA_1LF0LG_1LD0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RE0LD_0LC1RA_1RF0RG_1RD0LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_23 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RE0LD_0RC1LA_1RB1LF_0LC---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LE0RD_0LC1RA_1LB1RF_0RC---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6044_24 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LA0LD_0LC---_1LB1RF_1RB0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1RA0RD_0RC---_1RB1LF_1LB0LG_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
