(* CTL7D_111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_00 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD1RE_1LE0RC_1LF1LA_0LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD1LE_1RE0LC_1RF1RA_0RG0RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_01 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD1RG_1LE0RC_1LF1LA_0LB0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD1LG_1RE0LC_1RF1RA_0RB0RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_02 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD---_0RF0LE_1LD1LC_1LG1RD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_0RD---_0LF0RE_1RD1RC_1RG1LD_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_03 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD---_0RG1LE_0LD0RF_1RA0LC_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD---_0LG1RE_0RD0LF_1LA0RC_1LG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_111_04 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD1RF_0LE---_1LA0LE_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD1LF_0RE---_1RA0RE_0LA0RG_1RC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0RA_0RF0LE_1LD1LC_1LB1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_0RD0LA_0LF0RE_1RD1RC_1RB1LD_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LF_0LF0LE_1LF0LD_1RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RF_0RF0RE_1RF0RD_1LA0LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_1LE1LG_0LG0LF_1LG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_1RE1RG_0RG0RF_1RG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_08 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_1RE0LG_0RF1RE_1RA0LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RD1RC_1LE0RG_0LF1LE_1LA0RC_1LD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_09 : ~halts (TM_from_str "1RB0RG_0LC0LA_1RF1RD_0RE0LA_1RC0LF_1LE1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1LF1LD_0LE0RA_1LC0RF_1RE1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_10 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LA0RD_1LE---_0LF0LF_1LA0LD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_0RA0LD_1RE---_0RF0RF_1RA0RD_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_111_11 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD1LC_1LF1RE_0RB---_0LC0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LD1RC_1RF1LE_0LB---_0RC0RG_1RE0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_12 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RF0LD_0LE0RA_1LB1LC_0RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LF0RD_0RE0LA_1RB1RC_0LA0LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_0RB1LE_1LC0LD_1RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RD1LC_0LB1RE_1RC0RD_1LA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_14 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RD0LC_1RE1RA_1RF0RA_1LB---_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1LD0RC_1LE1LA_1LF0LA_1RB---_0RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_15 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RA1LD_1RE0LB_0LC1RF_0LD0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RC_0LA1RD_1LE0RB_0RC1LF_0RD0LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_16 : ~halts (TM_from_str "1RB0RG_0LC1LC_1RF1RD_0RE0LA_1RC0LF_1LE1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RC_1LF1LD_0LE0RA_1LC0RF_1RE1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_17 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LD1RC_1LA0LE_0LB---_0RC0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_1RD1LC_1RA0RE_0RB---_0LC0LA_0RF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_18 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD0RD_1RE0LF_1RC0RB_1LC1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RD0LD_1LE0RF_1LC0LB_1RC1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_19 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RD0LB_0RE1RB_1LF---_1RA0LD_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1LD0RB_0LE1LB_1RF---_1LA0RD_0LF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_20 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1LG_1LE1LG_0LF0LC_1RB0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1RG_1RE1RG_0RF0RC_1LB0RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_21 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LE_1RE0LC_1RF1LC_1RG1RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RE_1LE0RC_1LF1RC_1LG1LA_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_22 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE0LE_1RF0LD_0RC1LC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_1RE0RE_1LF0RD_0LC1RC_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_23 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE0LE_1RF0LD_0RC1LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_1RE0RE_1LF0RD_0LC1RC_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_24 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LE_0RE1RA_1RF0LF_1LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RE_0LE1LA_1LF0RF_1RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
