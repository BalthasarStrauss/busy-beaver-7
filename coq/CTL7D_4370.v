(* CTL7D_4370.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4370) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LC1LC_0RA0RC_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE1RD_0RC1RC_0LA0LC_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_01 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1LC_---1RE_0RG0LF_1RA1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1RC_---1LE_0LG0RF_1LA1RF_0LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RB_1LE0LD_0RE0LF_1LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LB_1RE0RD_0LE0RF_1RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RG_1LC0RF_1RG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE0LG_1RC0LF_1LG---_1RB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_04 : ~halts (TM_from_str "1RB0LD_0LC---_1LF1RD_1RE0LA_0RF0RA_0RG0LA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RF1LD_1LE0RA_0LF0LA_0LG0RA_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4370_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1RE0RF_1LF0RD_0RC0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---1RD_1LE0LF_1RF0LD_0LC0RG_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RF0RD_1LA0LE_1RC0LG_1LD0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_0LF0LD_1RA0RE_1LC0RG_1RD0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_07 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LG1RD_0RE1RG_1RF---_0LG0RB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_1RG1LD_0LE1LG_1LF---_0RG0LB_1RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_08 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1RC_1LG1LA_0RC0LF_---1RC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RD1LC_1RG1RA_0LC0RF_---1LC_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_09 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_1RE1LF_0RA0RA_---0LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_1LE1RF_0LA0LA_---0RA_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_10 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_11 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1LA_1LA1LD_0RF0LA_---0RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD1RA_1RA1RD_0LF0RA_---0LG_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_12 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RF_1LE0RF_0LA0LE_1LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1LD1LF_1RE0LF_0RA0RE_1RG---_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_13 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD0RG_1LD1LE_1RF0LC_1RA0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_0RD0LG_1RD1RE_1LF0RC_1LA0LF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_14 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LC0RD_0RE1LD_1RF1LF_1LA0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RC0LD_0LE1RD_1LF1RF_1RA0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4370_15 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LC_1RE0LG_1RF1RB_1LE---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RC_1LE0RG_1LF1LB_1RE---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4370_16 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_17 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD1LC_1RE1LF_---1RA_0LD1LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD1RC_1LE1RF_---1LA_0RD1RG_1LB0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_18 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LD_1RE0LA_0RB1RF_0RG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RD_1LE0RA_0LB1LF_0LG0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_19 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD1LD_1RE0LC_0RF0LD_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1LD1RD_1LE0RC_0LF0RD_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_20 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LA1RC_1RG1LE_0RF1RA_1RC0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1RA1LC_1LG1RE_0LF1LA_1LC0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_21 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RF_0LE1LA_0LB0LE_0RB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB1LF_0RE1RA_0RB0RE_0LB1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_22 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD---_1RE0RF_1LA0RG_1LA1RF_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_0LD---_1LE0LF_1RA0LG_1RA1LF_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0RE1LA_0LA0LA_0RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0LE1RA_0RA0RA_0LC1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4370_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RF_1LA0LE_1LD1RG_0RE1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LF_1RA0RE_1RD1LG_0LE1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
