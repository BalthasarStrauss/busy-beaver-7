(* CTL7D_4366.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4366) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_---1LD_1RC0RE_0LG1LF_1LE0LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---1RD_1LC0LE_0RG1RF_1RE0RE_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RG1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4366_02 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LE0RB_0LC1RB_1LF0LE_1RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RE0LB_0RC1LB_1RF0RE_1LA1RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LB1RA_0LF1LE_1RF0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RB1LA_0RF1RE_1LF0LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LE1RA_1RA1LF_1RE1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RE1LA_1LA1RF_1LE1RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0LD_0RB0RA_1RF0LC_---1RD_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE0RD_0LB0LA_1LF0RC_---1LD_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LD1RE_1RB1LE_1RA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RD1LE_1LB1RE_1LA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LB0RG_1LA0RC_0RE---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE1RD_0RB0LG_1RA0LC_0LE---_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_08 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RG_1RE1LD_1RA0LF_1RC1LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LG_1LE1RD_1LA0RF_1LC1RF_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_1RG0RE_1RD0LF_1LE0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD---_1LG0LE_1LD0RF_1RE0RE_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RA_1LE0LF_1LB0LD_0LC1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LA_1RE0RF_1RB0RD_0RC1LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_0LE1LE_1RF1LD_0RB0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_0RE1RE_1LF1RD_0LB0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4366_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RA_1LE0LE_1RF0LD_1RC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1LA_1RE0RE_1LF0RD_1LC0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
