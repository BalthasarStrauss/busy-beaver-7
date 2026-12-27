(* CTL7D_3723.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3723) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_00 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD1LB_1RA0LA_1RF0RA_0RD1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD1RB_1LA0RA_1LF0LA_0LD1LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0RF_0RC1LG_---1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0LF_0LC1RG_---1LA_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_0RE0LC_1LF---_1RG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LG0RD_0LE0RC_1RF---_1LG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD1LD_1RA0LC_0RF0RC_1RC0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD1RD_1LA0RC_0LF0LC_1LC0RB_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_04 : ~halts (TM_from_str "1RB1RE_1LC1LG_---0LD_1LE1LB_0RA1RF_1RE1LG_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_---0RD_1RE1RB_0LA1LF_1LE1RG_0RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_0LE1LC_1LF---_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_0RE1RC_1RF---_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RB0LD_1RE0LC_1RB---_1LB0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LB0RD_1LE0RC_1LB---_1RB0LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_07 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1RA_0LA0LF_1LB1RG_0LE0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1LA_0RA0RF_1RB1LG_0RE0LC_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0LC1LC_0RA0LG_0RE1RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_0RC1RC_0LA0RG_0LE1LA_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3723_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD0LC_0LE0RB_1RF1LC_1RD0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RD0RC_0RE0LB_1LF1RC_1LD0LB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_11 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_1LE0LG_1RA0LB_1LB1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_1RE0RG_1LA0RB_1RB1LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_12 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RD1LC_1RE0LD_1RA0RG_1LE1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LA_1LD1RC_1LE0RD_1LA0LG_1RE1RB_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_13 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_0LE1LF_0RB---_1LD0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_0RE1RF_0LB---_1RD0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_14 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_0LE1LF_1LF---_1LB0LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_0RE1RF_1RF---_1RB0RG_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_15 : ~halts (TM_from_str "1RB1RF_0RC0LB_1RD1RE_1LB1LD_---0RA_1RG1RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1LD1LE_1RB1RD_---0LA_1LG1LF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_16 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LD0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RD0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_17 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0RG0LG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0LG0RG_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_18 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD1RA_1LE1LA_1RC0LD_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1RD1LA_1RE1RA_1LC0RD_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3723_19 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LC1LD_1LE0LD_0RA1RG_1RE0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_1RC1RD_1RE0RD_0LA1LG_1LE0LA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_20 : ~halts (TM_from_str "1RB1RF_0RC1LG_0RD0LA_0LE0RB_1LF---_1LA1LD_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_0LD0RA_0RE0LB_1RF---_1RA1RD_0RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_21 : ~halts (TM_from_str "1RB1RF_1LC---_---0LD_1RE0LE_0RF1LC_1LG1RE_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_---0RD_1LE0RE_0LF1RC_1RG1LE_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_22 : ~halts (TM_from_str "1RB1RF_1LC---_---0LD_1RE0LE_0RF1LC_1LG1RE_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_---0RD_1LE0RE_0LF1RC_1RG1LE_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_23 : ~halts (TM_from_str "1RB1RF_1LC---_0RA1LD_1RC1LE_0LD1LB_1LF0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LA1RD_1LC1RE_0RD1RB_1RF0LG_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3723_24 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_0RE1RF_---1RF_1LC1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_0LE1LF_---1LF_1RC1LG_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
