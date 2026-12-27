(* CTL7D_4952.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4952) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_1LF1RE_0RB0RF_0RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_1RF1LE_0LB0LF_0LG0RB_---1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG0LE_---1RB_0RB1LD_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG0RE_---1LB_0LB1RD_0RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG1LE_---1LA_0RB0LD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG1RE_---1RA_0LB0RD_1RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG1LE_---1LA_0RB1LD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG1RE_---1RA_0LB1RD_1RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LC_0LE1LD_1LF1RA_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RC_0RE1RD_1RF1LA_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG1RD_1LF1RE_1LA0RF_1RE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RG1LD_1RF1LE_1RA0LF_1LE0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_06 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LD_1LE1LC_0RF1RA_1RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RD_1RE1RC_0LF1LA_1LG1LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_08 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LG_0RE1RF_1LC1LE_0RG1RD_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD1RG_0LE1LF_1RC1RE_0LG1LD_0RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_09 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RB_1LE0LD_0RF0LG_---0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LB_1RE0RD_0LF0RG_---0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_10 : ~halts (TM_from_str "1RB0LC_1RC1RB_0RD0RC_1LE1LA_0LF---_1LG0LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_0LD0LC_1RE1RA_0RF---_1RG0RF_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_11 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1RC0LE_1RF0LD_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1LC0RE_1LF0RD_1LA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_12 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0RG_1RC0LE_1RF0LD_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD0LG_1LC0RE_1LF0RD_1LA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1RG0LE_1LC1LA_1RD0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1LG0RE_1RC1RA_1LD0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_0RF1LE_---1LF_1LA0RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RC_0LF1RE_---1RF_1RA0LG_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_15 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_16 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RE_1RC0LE_1RF0LD_1RA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LE_1LC0RE_1LF0RD_1LA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_17 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_1LE0RF_1RD0LF_1RG0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD---_1RE0LF_1LD0RF_1LG0RE_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_18 : ~halts (TM_from_str "1RB0LD_0LC0LB_0LD1LC_1RE1RB_1RF---_1RG0RA_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RB_0RD1RC_1LE1LB_1LF---_1LG0LA_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_19 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD1LC_1RE0LE_1RF1LA_0LC0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD1RC_1LE0RE_1LF1RA_0RC0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_20 : ~halts (TM_from_str "1RB0LD_0LC1LD_0RB1LC_0LE0RE_1RF0LF_1RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_0LB1RC_0RE0LE_1LF0RF_1LA1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_21 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1RC_1LG1LA_0RC0LF_---1RC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RD1LC_1RG1RA_0LC0RF_---1LC_0LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4952_22 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RD0LB_1LE0RG_1LA0LE_0RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_0LD0RB_1RE0LG_1RA0RE_0LB1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_23 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_1LE1LD_1RF0LE_1RF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_1RE1RD_1LF0RE_1LF0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4952_24 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_1RE0LF_0RA0RA_1RB1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_1LE0RF_0LA0LA_1LB1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
