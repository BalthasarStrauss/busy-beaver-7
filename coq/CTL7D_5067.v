(* CTL7D_5067.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5067) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LG_0RF---_0LD0RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LA0RG_0LF---_0RD0LD_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE1LD_1RE1LC_1RG0LB_0LB---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE1RD_1LE1RC_1LG0RB_0RB---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE1LD_0LB1LE_0LG0RC_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LE1RD_0RB1RE_0RG0LC_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LF_0RF---_0LG0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RF_0LF---_0RG0RD_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LD_1RE1LB_0RF0RB_---0RG_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RD_1LE1RB_0LF0LB_---0LG_1RG1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC0LC_0RF1RC_0RG0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC0RC_0LF1LC_0LG0LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC0LF_1RC1RA_---1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC0RF_1LC1LA_---1RG_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_07 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD1LD_1LE0LB_1RF0RG_---1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD1RD_1RE0RB_1LF0LG_---1LA_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_08 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RD1RB_1LE0RA_1LF0LE_0LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LD1LB_1RE0LA_1RF0RE_0RG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_09 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LF_1RD0RF_0LD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RF_1LD0LF_0RD0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RC1LB_0LG0RA_1LD0RF_0LF1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1LC1RB_0RG0LA_1RD0LF_0RF1RC_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LA0LA_0LG1RF_0RC1RB_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RA0RA_0RG1LF_0LC1LB_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LA0LG_0LA1RF_0RC1RB_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RA0RG_0RA1LF_0LC1LB_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LA0LG_0LF1RF_0RC1RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RA0RG_0RF1LF_0LC1LB_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LA0LG_1LC1RF_0RC1RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RA0RG_1RC1LF_0LC1LB_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_15 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RD0RA_---1RF_1RB0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RC_1LD0LA_---1LF_1LB0RG_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_16 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RE1LD_1LA0LC_0LA0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LE1RD_1RA0RC_0RA0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_17 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_1RE1LC_1RG0LB_0LD---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_1LE1RC_1LG0RB_0RD---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_18 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_1RE1LC_1RG0LB_1LA---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_1LE1RC_1LG0RB_1RA---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LB0LF_1LD1RE_0LG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_1RB0RF_1RD1LE_0RG0LD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LC0LD_1RB0RB_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_1RC0RD_1LB0LB_0LD1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5067_21 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE0LA_1RF1RB_1LE---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1LE0RA_1LF1LB_1RE---_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5067_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE0LA_1RF1RB_1RG---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1LE0RA_1LF1LB_1LG---_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_23 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD---_1LE0LE_0RG0LF_1RE0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD---_1RE0RE_0LG0RF_1LE0LG_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5067_24 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD0RE_0LG1LE_1LF0LB_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_0RD0LE_0RG1RE_1RF0RB_0LG1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
