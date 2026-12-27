(* CTL7D_4710.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4710) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_1RG0LB_1RB0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_1LG0RB_1LB0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_01 : ~halts (TM_from_str "1RB1RE_0LC0RG_0LD1LC_1LE0RF_1RA0LF_0RA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0RD1RC_1RE0LF_1LA0RF_0LA1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_02 : ~halts (TM_from_str "1RB1RE_1LB0RC_1LE0LD_1RC1LC_1RG0RF_1LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_1RE0RD_1LC1RC_1LG0LF_1RD1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_03 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LD_1RA1LF_0RG1RA_1LD0LC_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD1RD_1LA1RF_0LG1LA_1RD0RC_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1LD_0RE1LC_1RA0LD_0LE1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1RD_0LE1RC_1LA0RD_0RE1RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_---1LD_1RA1LB_1RA0LF_0RE1LF_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_---1RD_1LA1RB_1LA0RF_0LE1RF_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_06 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LB0LD_1RD1RA_1LF1RG_1LB0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RB0RD_1LD1LA_1RF1LG_1RB0LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_1LE1LG_0RA1LE_1RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_1RE1RG_0LA1RE_1LA0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_09 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1LD_1LC0LC_0RA0LE_1LC1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE1RD_1RC0RC_0LA0RE_1RC1RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4710_10 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD0LB_1RE---_1LF0LE_1RA1RC_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD0RB_1LE---_1RF0RE_1LA1LC_1RE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LC_1LE0RD_1RA0LE_1RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD0RC_1RE0LD_1LA0RE_1LD1LG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_0LE1LB_0RF1LE_1RA0LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_0RE1RB_0LF1RE_1LA0RE_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RE0LD_0RE1LF_0RA0LG_0LB0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LE0RD_0LE1RF_0LA0RG_0RB0RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_14 : ~halts (TM_from_str "1RB1RF_1RC1LA_0RD0LE_1LE1RD_1LF1LC_1RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_0LD0RE_1RE1LD_1RF1RC_1LG0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_15 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RE_0RB0LE_1LC0LE_0RD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LE_0LB0RE_1RC0RE_0LD0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_16 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RF_1RE0LB_0RD1RC_1LB0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LF_1LE0RB_0LD1LC_1RB0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_17 : ~halts (TM_from_str "1RB1RG_0RC0LF_0LD---_1LE0LE_1RF0LD_1LG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0RD---_1RE0RE_1LF0RD_1RG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_18 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_0RA1RE_1RF1RD_0LA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_0LA1LE_1LF1LD_0RA---_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LB0LD_1RE1RA_1RD0RA_1LB0RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RB0RD_1LE1LA_1LD0LA_1RB0LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4710_20 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LE0LE_0RB0LF_1LD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LB_1RE0RE_0LB0RF_1RD0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
