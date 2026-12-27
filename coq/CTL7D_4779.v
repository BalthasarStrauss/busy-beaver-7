(* CTL7D_4779.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4779) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1RG_1LE1RB_1RF1LF_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD1LG_1RE1LB_1LF1RF_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0RF_1RE1LD_1RB1LF_1RD1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0LF_1LE1RD_1LB1RF_1LD1RB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4779_02 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RG1RD_1RE---_0RF0RB_1LA0LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0LG1LD_1LE---_0LF0LB_1RA0RF_1RF0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4779_03 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF0LB_1LA0LF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF0RB_1RA0RF_1LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LC_1LE1RA_1RF0RE_1LG0LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RC_1RE1LA_1LF0LE_1RG0RA_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RA_1LE0LF_0RF1LC_0LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LA_1RE0RF_0LF1RC_0RA1RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_06 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1RB_1LE1RD_0LA1LA_---0LE_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1LB_1RE1LD_0RA1RA_---0RE_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_07 : ~halts (TM_from_str "1RB0LG_0RC1RD_1RD---_0RE0RA_1RF0LC_0LA1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1LD---_0LE0LA_1LF0RC_0RA1LA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC1RD_0RB1LE_1LD0RD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC1LD_0LB1RE_1RD0LD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4779_09 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LD0LC_1RE0LA_0RF1RD_1RB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RD0RC_1LE0RA_0LF1LD_1LB1RA_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_10 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LF1LD_1RE0LC_---1RD_0RA1LF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RF1RD_1LE0RC_---1LD_0LA1RF_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE0LC_0RF0RB_0LB1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_1RE0RC_0LF0LB_0RB1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RG1LD_1LE---_0RF1RE_1LC1LA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LG1RD_1RE---_0LF1LE_1RC1RA_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4779_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB1RA_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4779_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE0LA_1LB1RD_1RB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_1LE0RA_1RB1LD_1LB1RA_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1RD_1LG1RE_0LF0RC_0LA1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---1LD_1RG1LE_0RF0LC_0RA1RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_16 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1LD_1LA0LC_0LF0LE_1RF0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1RD_1RA0RC_0RF0RE_1LF0LB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_17 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF0RD_1LC1RE_0RD1RC_1LA0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF0LD_1RC1LE_0LD1LC_1RA0RC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4779_18 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RF0RD_0LE1RE_1RC---_1LA0RC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1LF0LD_0RE1LE_1LC---_1RA0LC_0RA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_19 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA1LC_---1RE_1RA1RF_0RE0LE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA1RC_---1LE_1LA1LF_0LE0RE_0RF0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LB0RA_0LD1RF_1LC1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RB0LA_0RD1LF_1RC1LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4779_21 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1RE1RF_0RB1RD_---0LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1LE1LF_0LB1LD_---0RA_1RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_22 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RD0RE_1LC0RF_---1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LD0LE_1RC0LF_---1LA_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RD0RE_1RB0RF_---1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LD0LE_1LB0LF_---1LA_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4779_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE1LD_0LB1LE_1LA0RC_0RE---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE1RD_0RB1RE_1RA0LC_0LE---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
