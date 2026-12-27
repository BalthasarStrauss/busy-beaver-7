(* CTL7D_2676.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2676) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_00 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE1LD_1LB1LG_---1RF_0RA1RF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LE1RD_1RB1RG_---1LF_0LA1LF_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_01 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE1LD_1RE0RA_1RF1RB_1LA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LE1RD_1LE0LA_1LF1LB_1RA1LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG0LD_1LA---_0LF0RF_1LB0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RG0RD_1RA---_0RF0LF_1RB0LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF1LD_1LE0LA_1LC0RF_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF1RD_1RE0RA_1RC0LF_0LA1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD1LC_0RE0LA_---1RB_1RG1LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD1RC_0LE0RA_---1LB_1LG1RD_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1LD_1LE1LC_0RA0LD_1RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RA1RD_1RE1RC_0LA0RD_1LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2676_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LF1LD_1RE0LA_0RB0RC_0RD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RF1RD_1LE0RA_0LB0LC_0LD1RF_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_07 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LG_1LE1RA_0RG1LF_0LA0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RG_1RE1LA_0LG1RF_0RA0RE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1LE_---1RE_1RF1LB_1LA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1RE_---1LE_1LF1RB_1RA0RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1RG_1LE0RE_0LF0LF_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1LG_1RE0LE_0RF0RF_1LA0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1RE_1LA0RG_1LF1RB_0LA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1LE_1RA0LG_1RF1LB_0RA1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_12 : ~halts (TM_from_str "1RB0LF_1RC1LC_0LD1RG_1LD0RE_1LF1RB_1LA0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0RD1LG_1RD0LE_1RF1LB_1RA0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_13 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1RG_1RE1LB_1LD---_0RD0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD1LG_1LE1RB_1RD---_0LD0RD_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_14 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE0LB_1RF1LD_---1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LB_1RE0RB_1LF1RD_---1RB_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RB_1RE1RG_1LA1LF_1LB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LB_1LE1LG_1RA1RF_1RB0RE_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_16 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0LC0RG_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0RC0LG_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_17 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LD1LB_1RE1RC_1RA1RF_0RG---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RD1RB_1LE1LC_1LA1LF_0LG---_0LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_18 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RD1LA_0RE0RD_1RF1RC_1LA0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LD1RA_0LE0LD_1LF1LC_1RA0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_19 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE0LF_0RD1RF_0LD1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE0RF_0LD1LF_0RD1RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_20 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE0RD_1RC0RA_0LF0LC_1LA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE0LD_1LC0LA_0RF0RC_1RA1LF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_21 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LF0RD_1LE---_1LF1LA_1RB1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RF0LD_1RE---_1RF1RA_1LB1LG_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2676_22 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RE0LE_1LA0RF_1LB1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RD1RC_1LE0RE_1RA0LF_1RB1RA_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LD_1LE0RB_0RF0LF_1LC1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RD_1RE0LB_0LF0RF_1RC1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2676_24 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1LC_0RE0LF_1LA1RD_---1RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD1RC_0LE0RF_1RA1LD_---1LE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
