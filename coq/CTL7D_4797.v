(* CTL7D_4797.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4797) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA0RF_---1LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA0LF_---1RE_0LD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4797_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1RD_0LE1LD_1LF0LB_1RG0RD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1LD_0RE1RD_1RF0RB_1LG0LD_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0RD_---1LC_1LF0LG_1RB0LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0LD_---1RC_1RF0RG_1LB0RE_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_1RF0LB_0RD---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_1LF0RB_0LD---_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE1LD_0LC---_0LF0LE_1LG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0LE1RD_0RC---_0RF0RE_1RG---_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_05 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0LC_0RE0LB_1RF0LB_0RA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_0RD0RC_0LE0RB_1LF0RB_0LA1LD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4797_06 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LE0RB_1LE1RB_1LF0LE_1RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RE0LB_1RE1LB_1RF0RE_1LA1RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_0LE1LE_1RF1LD_0RB0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_0RE1RE_1LF1RD_0LB0LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1RE0LA_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1LE0RA_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_---1LE_1RB0LF_1RG0LE_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_---1RE_1LB0RF_1LG0RE_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_10 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LE_1RF0LC_0LD0RA_0LD1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RE_1LF0RC_0RD0LA_0RD1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD1RA_1LB1RE_0RF0LF_1RD0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD1LA_1RB1LE_0LF0RF_1LD0RD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4797_12 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
