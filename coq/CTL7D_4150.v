(* CTL7D_4150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4150_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1LB_1LE1RG_1LF1RC_---0LA_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD1RB_1RE1LG_1RF1LC_---0RA_0LA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_01 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_1LE0RE_0RA0LB_1LB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0LG_1RE0LE_0LA0RB_1RB1RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_02 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0LE_0LA0LC_0LC0RF_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1RD0RE_0RA0RC_0RC0LF_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_03 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD---_1LE1LD_0LF0LD_1LG0RA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD---_1RE1RD_0RF0RD_1RG0LA_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_04 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1LD_1LA1RG_---0LF_1RG0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD1RD_1RA1LG_---0RF_1LG0RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_05 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD1LB_1RE1LC_0RA0RF_0RG0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_0RD1RB_1LE1RC_0LA0LF_0LG0LB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_06 : ~halts (TM_from_str "1RB1RE_1RC1RA_0LD0LE_1RF0LE_0RG1LC_0RB---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_0RD0RE_1LF0RE_0LG1RC_0LB---_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_07 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_0RB---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_0LB---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LF1LG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RF1RG_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD1RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LG0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RG0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_11 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD1LF_1RB0LE_1RD0LD_0RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD1RF_1LB0RE_1LD0RD_0LE0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_12 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_0LE1LD_0RF0LC_1RG1RE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_0RE1RD_0LF0RC_1LG1LE_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_13 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_0LE0LD_1RE1LB_0RG0RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_0RE0RD_1LE1RB_0LG0LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_14 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0RD_1RF1RE_1LF---_0RA0LB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0LD_1LF1LE_1RF---_0LA0RB_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LF1LD_1LE0RB_1RB0LD_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RF1RD_1RE0LB_1LB0RD_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_16 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RD1LD_1LE0RF_1LA---_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0LD1RD_1RE0LF_1RA---_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_17 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0RE1LE_1LB0LE_0RC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0LE1RE_1RB0RE_0LC1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_18 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1RA1LE_1LB0LE_0RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1LA1RE_1RB0RE_0LC1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LB_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_20 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LE0LF_0RA0LB_1RD0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_1RE0RF_0LA0RB_1LD0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_21 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0LC_1RD0RE_1RA0LB_1RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0RC_1LD0LE_1LA0RB_1LG1LE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_22 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LF0RD_---1LE_0LB0RC_0RG0LA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RF0LD_---1RE_0RB0LC_0LG0RA_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_23 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1LF0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1RF0RG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4150_24 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE1LA_1LG0LB_1RA---_1LB1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE1RA_1RG0RB_1LA---_1RB1LG_0LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
