(* CTL7D_6269.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6269) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_00 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RB1LG_---1LF_0RD0RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LB1RG_---1RF_0LD0LF_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RB0RE_0LA0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LB0LE_0RA0LF_1LG0LD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_02 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LC1LA_0RB0RD_1LC0LF_1LG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RC1RA_0LB0LD_1RC0RF_1RG1LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_03 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LE1LD_1RA1LG_1LB0RD_1RG0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0RE1RD_1LA1RG_1RB0LD_1LG0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RE_1LB1LF_1RC1RB_0LD1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LE_1RB1RF_1LC1LB_0RD1RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_05 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LC1LD_1RB1RA_1RG1LF_0RB0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RC1RD_1LB1LA_1LG1RF_0LB0LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_06 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1LD1LA_0RB0RE_1LC0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1RD1RA_0LB0LE_1RC0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_07 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD---_1RE1LF_1LE1LA_0LF0RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD---_1LE1RF_1RE1RA_0RF0LG_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_08 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD0RG_1LE0LA_0LC0RA_---1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD0LG_1RE0RA_0RC0LA_---1LG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6269_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE1LA_1RA1LB_---1RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE1RA_1LA1RB_---1LG_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE0LF_0RD1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE0RF_0LD1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_11 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LE_1RA1RE_1RD0LF_0RD1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RE_1LA1LE_1LD0RF_0LD1RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6269_12 : ~halts (TM_from_str "1RB1RG_1LC0LG_1RF1LD_1LE---_1LF1RA_0LG0LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_1LF1RD_1RE---_1RF1LA_0RG0RE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
