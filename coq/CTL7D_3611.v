(* CTL7D_3611.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3611) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LF0LD_1LE0RA_0LC1LA_0RD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1RF0RD_1RE0LA_0RC1RA_0LD0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RG_0RA1RF_1RC0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LG_0LA1LF_1LC0RB_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RA0LD_1RE1LF_0RF---_0LC0LG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LA0RD_1LE1RF_0LF---_0RC0RG_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0LD_1LE---_0RE0LF_1LA0RA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0RD_1RE---_0LE0RF_1RA0LA_1LF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_1LD1RE_---0RF_1RD1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_1RD1LE_---0LF_1LD1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_05 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA1LD_1RE1LC_1RC1RF_1RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA1RD_1LE1RC_1LC1LF_1LG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_1LD1RE_0RF0RB_1RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_1RD1LE_0LF0LB_1LG0RB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3611_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG1LD_0LE1LE_1LA0RB_0LE1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RG1RD_0RE1RE_1RA0LB_0RE1LB_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_08 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0LD_1RE0LE_1RF1LE_1LA1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD0RD_1LE0RE_1LF1RE_1RA1LG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LG_1RE0LD_1RE0RF_1LC1RF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RG_1LE0RD_1LE0LF_1RC1LF_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_10 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0LF_0LE1LD_1RF1RE_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0RF_0RE1RD_1LF1LE_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_11 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD1RG_0LE0LD_0RF0LA_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RD1LG_0RE0RD_0LF0RA_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LF_1RF0LE_1LA1LE_0LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RF_1LF0RE_1RA1RE_0RD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LG_0LE0LD_0LF0LA_1RF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RG_0RE0RD_0RF0RA_1LF1RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3611_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LG_0RD1LA_0RF1RB_1LF0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD0RG_0LD1RA_0LF1LB_1RF0RC_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_0LA0LE_0RG1RF_0LA0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_0RA0RE_0LG1LF_0RA0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_16 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1LA_0LE---_0LF1LE_1RA0LC_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD1RA_0RE---_0RF1RE_1LA0RC_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_17 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0RE_0RB1LC_0LA0RF_0RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD0LE_0LB1RC_0RA0LF_0LG1LE_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_18 : ~halts (TM_from_str "1RB0LC_1RC1LG_0RD0RB_1LE0LA_0LF---_1LB0LF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_0LD0LB_1RE0RA_0RF---_1RB0RF_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_19 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1RG_0LE0LE_1LA0RF_1RE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1LG_0RE0RE_1RA0LF_1LE0RC_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_20 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LD_1LA1RE_0LF---_0LD1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1LD0RD_1RA1LE_0RF---_0RD1RF_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_21 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD---_1RE1LF_0RA1RF_1RG0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD---_1LE1RF_0LA1LF_1LG0RA_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_22 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA0LF_0RF1LA_1LG1LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---0LD_1RA0RF_0LF1RA_1RG1RA_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_23 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RA1LC_1LB1LF_1RA1RF_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_0LA1RC_1RB1RF_1LA1LF_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3611_24 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RF_0LE0LA_1RE1LC_1RG0RC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LF_0RE0RA_1LE1RC_1LG0LC_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
