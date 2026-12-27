(* CTL7D_4518.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4518) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_01 : ~halts (TM_from_str "1RB0LC_1LA0LF_0RD0LG_1RE---_0RB1RC_1RD1RB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_0LD0RG_1LE---_0LB1LC_1LD1LB_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD---_0LD1LE_1LB0LE_0RF0RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD---_0RD1RE_1RB0RE_0LF0LG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RA1LC_0RE1RA_1LD1RF_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LA1RC_0LE1LA_1RD1LF_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_04 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RE_0RF0LE_1LA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RE0LE_0LF0RE_1RA0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_05 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD---_1LG0RE_0LA1RF_1LB0RD_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD---_1RG0LE_0RA1LF_1RB0LD_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_06 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1LA_1RE0LF_1LC1RG_0LA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_0LD1RA_1LE0RF_1RC1LG_0RA---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_07 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RE1LB_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LE1RB_1LG1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_08 : ~halts (TM_from_str "1RB0LE_0LC1LC_1RD0LC_1LA0LB_1RF---_0RF1RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RC_1LD0RC_1RA0RB_1LF---_0LF1LG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LE_1LA1LG_1LE0LF_0LD1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0RE_1RA1RG_1RE0RF_0RD1RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_10 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA0LD_0LE1LG_1RF---_0RF0RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1RA0RD_0RE1RG_1LF---_0LF0LC_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_11 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RF_0RB0LB_0LA---_0LF0RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1RD0LF_0LB0RB_0RA---_0RF0LG_0LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_12 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RA_1LF1LE_0RC0LD_1RG0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD1LA_1RF1RE_0LC0RD_1LG0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_13 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RG_0LD1LA_0RE0RC_1RC0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LG_0RD1RA_0LE0LC_1LC0RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LG0LD_1LE---_0RB0RA_1RE1RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RG0RD_1RE---_0LB0LA_1LE1LB_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD1LC_1LA1RE_0RF1RD_---1LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RD1RC_1RA1LE_0LF1LD_---1RG_1RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RB0RE_1LB1RG_0RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1LB0LE_1RB1LG_0LA1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1LA_0RD1RE_0RB---_0LA0RG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LC1RA_0LD1LE_0LB---_0RA0LG_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1RD_0LA0RC_1LD0RA_1LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1LD_0RA0LC_1RD0LA_1RC1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD0LD_1LA1LD_0RF1RG_---1LB_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LD0RD_1RA1RD_0LF1LG_---1RB_0LB1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_20 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0RE0RC_1LA0RC_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0LE0LC_1RA0LC_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_21 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1LA_0LD1LE_1LB0LE_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD1RA_0RD1RE_1RB0RE_1LG---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_22 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0LG_1RE0RB_1LA---_0LA1LF_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0RG_1LE0LB_1RA---_0RA1RF_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4518_23 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RC1RD_1RE---_0RF0RG_1LG0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_0LC1LD_1LE---_0LF0LG_1RG0LC_1RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4518_24 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1RG_1LD0LE_1LF---_0LA1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD1LG_1RD0RE_1RF---_0RA1RE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
