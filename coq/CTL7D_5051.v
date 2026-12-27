(* CTL7D_5051.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5051) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RG_1RE0LG_0LB1LE_1RB1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LG_1LE0RG_0RB1RE_1LB1LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LA_1LE1RB_0RF0LA_---1LB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RA_1RE1LB_0LF0RA_---1RB_0LF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1RE---_1RF1LF_0RA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RC_1LE---_1LF1RF_0LA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_1RE---_1RB0RF_1RA0LD_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_1LE---_1LB0LF_1LA0RD_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD0RE_1RC1LG_0RF1RB_---0LB_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RD0LE_1LC1RG_0LF1LB_---0RB_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LG_1LC1LB_1RA0LF_---0RA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RG_1RC1RB_1LA0RF_---0LA_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RD1LA_1RE0RE_1LD1RF_1RG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LD1RA_1LE0LE_1RD1LF_1LG---_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_1LE1LA_0RF---_0LC0RB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG0RD_1RE1RA_0LF---_0RC0LB_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG1LA_1RA1LE_0LF1LG_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG1RA_1LA1RE_0RF1RG_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LC0LC_1RB0RF_0RG0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RC0RC_1LB0LF_0LG0RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_1RE---_1LA0RA_1LE0RE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_1LE---_1RA0LA_1RE0LE_1RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE1RB_1RG0LF_1RE0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1LE1LB_1LG0RF_1LE0RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG0LE_---1RB_0RB0LD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG0RE_---1LB_0LB0RD_1RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RC1LB_1RG0RE_0LF1RD_1LA---_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LC1RB_1LG0LE_0RF1LD_1RA---_1RF0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_14 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0LD_1LE1LD_1RF1LA_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RD0RD_1RE1RD_1LF1RA_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_15 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RE0LD_1RE1LC_1RA0LF_---1LA_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LE0RD_1LE1RC_1LA0RF_---1RA_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_16 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1RG_1LB1RD_0LF0LD_1RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1LG_1RB1LD_0RF0RD_1LA0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_17 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1RG_1LB1RD_0LF0LD_1RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD1LG_1RB1LD_0RF0RD_1LA0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5051_18 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1LG_1RE---_0LF1RA_1LA0RG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD1RG_1LE---_0RF1LA_1RA0LG_1RE1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_19 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LE0LD_1LB1LA_1LF---_1LA1RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RE0RD_1RB1RA_1RF---_1RA1LG_0LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_20 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD1LC_1RF0LE_---1LA_0RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_1LD1RC_1LF0RE_---1RA_0LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_21 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1RC_1LG1LA_0RC1LF_---1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RD1LC_1RG1RA_0LC1RF_---1RA_0LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_22 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1RC_1LG1LA_0RC1LF_---1LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RD1LC_1RG1RA_0LC1RF_---1RA_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5051_23 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RD0RB_1LE0RG_1LA0LE_0RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_0LD0LB_1RE0LG_1RA0RE_0LB1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5051_24 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LD1LC_1RE1LD_0RA0RF_---1LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0RD1RC_1LE1RD_0LA0LF_---1RB_1LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
