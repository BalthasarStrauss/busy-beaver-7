(* CTL7D_466.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 466) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1RG_0LC0RE_1LF1RB_1LA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD1LG_0RC0LE_1RF1LB_1RA0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD---_1LE0RF_0LE1LA_1RG1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD---_1RE0LF_0RE1RA_1LG1RF_0LB0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RG_1LE0RE_0LF0LF_1RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0LG_1RE0LE_0RF0RF_1LA0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RB_1LE0LG_0LA0LE_1LE0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1LB_1RE0RG_0RA0RE_1RE0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RB_1LE1LG_0LA0LE_1LE0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1LB_1RE1RG_0RA0RE_1RE0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RG_1LE0RE_0LF0LF_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1LG_1RE0LE_0RF0RF_1LA0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RA_0RG1LE_1RA0LD_---1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0LA_0LG1RE_1LA0RD_---1RB_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RE_1LF1LC_---1RD_1LG1LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0LE_1RF1RC_---1LD_1RG1RD_0RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LE1RB_0LF1LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LG_1RE1LB_0RF1RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RE_---0RC_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1LE_---0LC_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD0RG_1LE1RB_0LF1LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD0LG_1RE1LB_0RF1RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD0RG_1LE1RB_1RF1LF_0LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD0LG_1RE1LB_1LF1RF_0RA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RG_0RE---_1LE0LA_1RC0LB_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0LD1LG_0LE---_1RE0RA_1LC0RB_1LB1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_0RB0LE_0LC0LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LA_0LB0RE_0RC0RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_1RA0LE_0RG1LD_---1LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LA_1LA0RE_0LG1RD_---1RB_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_15 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RA_1LA0LD_1RE0RB_---0LG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LA_1RA0RD_1LE0LB_---0RG_0LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_16 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD---_1LE1LD_1RA0LD_1RG1RF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD---_1RE1RD_1LA0RD_1LG1LF_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RB_1LE1RC_0LA0LE_0RG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LB_1RE1LC_0RA0RE_0LG0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_18 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RB_1LE1RC_0LA0LE_1LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LB_1RE1LC_0RA0RE_1RE0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_19 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_20 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RG_1LE0LD_0RB0LF_0RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LG_1RE0RD_0LB0RF_0LA0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_21 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD---_1RE0LA_1LE0LD_1RG1LA_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD---_1LE0RA_1RE0RD_1LG1RA_0LD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_22 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RG_1LE1RF_1RB0LA_1RE1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0LG_1RE1LF_1LB0RA_1LE1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_23 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD1LA_1LE0RA_1RG1LA_0LC0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD1RA_1RE0LA_1LG1RA_0RC0LE_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_466_24 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0RE_0LA1LD_1RA1LB_1RE0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0LE_0RA1RD_1LA1RB_1LE0RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
