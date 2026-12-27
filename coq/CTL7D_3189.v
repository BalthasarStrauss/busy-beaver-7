(* CTL7D_3189.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3189) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD0LC_1RE0LB_1LF0LA_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0LD0RC_1LE0RB_1RF0RA_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_01 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0RC_1LE0LA_1RB0LF_1LA---_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0LC_1RE0RA_1LB0RF_1RA---_0RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD1LA_0LE0LA_1RF---_1LA0RD_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD1RA_0RE0RA_1LF---_1RA0LD_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1LF1LA_0LA1LF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1RF1RA_0RA1RF_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_04 : ~halts (TM_from_str "1RB0LG_1LB1RC_---0RD_1RE1LD_1RF1LA_1LD0LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_---0LD_1LE1RD_1LF1RA_1RD0RC_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_05 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA1LD_1RE1LC_1RA1LB_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA1RD_1LE1RC_1LA1RB_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LA0LD_1RE1LE_0RF0LC_---0RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RA0RD_1LE1RE_0LF0RC_---0LB_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0RD_---0RB_1LF1RG_0LG0LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0LD_---0LB_1RF1LG_0RG0RC_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3189_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE1RD_---0RC_1RF0LF_1LA1LF_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LE1LD_---0LC_1LF0RF_1RA1RF_0RF1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1LA_0RE---_1RB0RF_1LG0RC_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD1RA_0LE---_1LB0LF_1RG0LC_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE0LF_1LE1RF_---1RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE0RF_1RE1LF_---1LA_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_0RE1LA_1LE1RF_1RB1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RD_0LE1RA_1RE1LF_1LB1RD_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF1LA_1LE1LA_0RF---_1RB0RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RF1RA_1RE1RA_0LF---_1LB0LB_0RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LE1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RE1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RE1LA_---0LC_1RF0RC_1LC1RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LE1RA_---0RC_1LF0LC_1RC1LE_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_15 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RA0LA_0LB0RF_---1RA_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LA0RA_0RB0LF_---1LA_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_16 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0RC_1LE0RC_1LB0LF_1LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD0LC_1RE0LC_1RB0RF_1RA0RE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_17 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD0RA_1RE1LF_1LD0RG_0LA---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD0LA_1LE1RF_1RD0LG_0RA---_1RB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_18 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RC_1RE0LD_1LF1RA_---1LB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LC_1LE0RD_1RF1LA_---1RB_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RE_1LG0LE_0RD1RF_1RC---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LE_1RG0RE_0LD1LF_1LC---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1LG1LE_---0LA_1LD1RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1RG1RE_---0RA_1RD1LA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RC0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LC0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_22 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0RF_1LE0RG_1LF---_1LA1LA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0LF_1RE0LG_1RF---_1RA1RA_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_23 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_1LF0RE_1LF1RB_1LA0RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD---_1RF0LE_1RF1LB_1RA0LE_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3189_24 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_0LA0RE_1LG1RF_1LG0RB_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD---_0RA0LE_1RG1LF_1RG0LB_0RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
