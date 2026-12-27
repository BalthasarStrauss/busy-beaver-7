(* CTL7D_4461.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4461) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_---1LD_1LA0RE_1RC1LF_1RB1LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_---1RD_1RA0LE_1LC1RF_1LB1RC_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_01 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RE_1LG0LF_1RA1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE1LE_1RG0RF_1LA1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_02 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LA_1LD0LE_0LF1LE_1RG---_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RA_1RD0RE_0RF1RE_1LG---_1LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_03 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA0RG_0LD1LE_1LF0LE_1RG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RA0LG_0RD1RE_1RF0RE_1LG---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_04 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0LD_1LC1LD_0LF1RG_0RF1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE0RD_1RC1RD_0RF1LG_0LF1LA_0RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RG_1LF1LA_---0LD_0LA0LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LG_1RF1RA_---0RD_0RA0RF_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_06 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA0RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA0LA_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_07 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RE1LD_1LB1LG_1RA0LB_---0RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0LE1RD_1RB1RG_1LA0RB_---0LA_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_08 : ~halts (TM_from_str "1RB1LB_0LC0LD_1LF1LA_0RB0RE_1RD0RF_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RD_1RF1RA_0LB0LE_1LD0LF_1LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_0LD0RA_0LE0RD_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0RD0LA_0RE0LD_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_10 : ~halts (TM_from_str "1RB1LB_0RC0RB_1RD0LE_1LA1LG_1LE0LF_0LD1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_1LD0RE_1RA1RG_1RE0RF_0RD1RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4461_11 : ~halts (TM_from_str "1RB1LB_0RC0RD_0RD1RA_0LE0RA_1LF---_1LG0RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LD_0LD1LA_0RE0LA_1RF---_1RG0LG_0RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_12 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0LA_0RE1LE_0LG1RF_1RC0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0RA_0LE1RE_0RG1LF_1LC0LF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_13 : ~halts (TM_from_str "1RB1LB_1LC1LC_1LF0RD_1RE1LD_---1RC_1RB0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_1RF0LD_1LE1RD_---1LC_1LB0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0LC_1RE---_0RE1RF_1LG0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0RC_1LE---_0LE1LF_1RG0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_15 : ~halts (TM_from_str "1RB1LC_1LC---_1LB1LD_1LE0LA_0RF0LF_0LA1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1RB1RD_1RE0RA_0LF0RF_0RA1LG_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_16 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RF_1LG0RB_0RF1LE_1RD1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LF_1RG0LB_0LF1RE_1LD1LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RB1LE_1LE0LF_1LA0LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD---_0LB1RE_1RE0RF_1RA0RA_1LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0RD_1LA0LE_1LE0LF_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0LD_1RA0RE_1RE0RF_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_19 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD1LF_1LA0RG_1RA0LE_---1RA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD1RF_1RA0LG_1LA0RE_---1LA_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_20 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LA_0LE1LB_1LE0LF_0LG1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0RA_0RE1RB_1RE0RF_0RG1RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_21 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LA0LD_1RE0LG_0RE1RC_1RB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1RA0RD_1LE0RG_0LE1LC_1LB0RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_22 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RG0LE_1RB1LF_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LG0RE_1LB1RF_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_23 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0LE_1LE1LD_1RG1LF_1LG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_0RD0RE_1RE1RD_1LG1RF_1RG---_1RC0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4461_24 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LC1LD_1LE0LD_1LF---_1RF0LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RC1RD_1RE0RD_1RF---_1LF0RA_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
