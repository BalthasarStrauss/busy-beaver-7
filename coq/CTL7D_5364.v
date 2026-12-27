(* CTL7D_5364.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5364) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB1LD_1LE0RG_0RF0LG_---0LB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB1RD_1RE0LG_0LF0RG_---0RB_1RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_01 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD1RA_0LE0RG_---1LF_1RD0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD1LA_0RE0LG_---1RF_1LD0RC_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_02 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LE1RD_0RC0RB_---0LF_1RG1LF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RE1LD_0LC0LB_---0RF_1LG1RF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_03 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0LE_1LE1RD_0LF1RF_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0RE_1RE1LD_0RF1LF_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RD_0LF0LD_0RA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LD_0RF0RD_0LA0RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_05 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RD_0LF0LD_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LD_0RF0RD_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_06 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RG_0LF0LD_0RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LG_0RF0RD_0LA0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_07 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RG_0LF0LD_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LG_0RF0RD_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_08 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1RE1RG_0LF0LD_0RA1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1LE1LG_0RF0RD_0LA1RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_09 : ~halts (TM_from_str "1RB1RC_1RC1RG_0RD1LE_1RE0RB_1LF0LA_0LF0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_0LD1RE_1LE0LB_1RF0RA_0RF0RE_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_10 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LE0RD_1RC0LB_0RA0LF_1LE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LE_1RE0LD_1LC0RB_0LA0RF_1RE1RG_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_11 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LE0RD_1RC0LB_0RA0LF_1LE1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_1RE0LD_1LC0RB_0LA0RF_1RE1RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_12 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD1LG_0LE0RF_0RA1LC_0LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_1RD1RG_0RE0LF_0LA1RC_0RG0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_13 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1LG_---1RE_1LF0LF_1RA0RF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1RG_---1LE_1RF0RF_1LA0LF_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_14 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1RF_---0RE_0RG1RA_0LB1LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1LF_---0LE_0LG1LA_0RB1RF_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_15 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1RF_---0RE_1RG1RA_0LB1LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1LF_---0LE_1LG1LA_0RB1RF_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RE1LD_0LC0RF_1LB1RA_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LE1RD_0RC0LF_1RB1LA_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD1LD_0LE0RF_1RC1LD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD1RD_0RE0LF_1LC1RD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_18 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RG_1RF0RA_---0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LG_1LF0LA_---0LG_1LE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_19 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RA0LD_0RE0LB_1RF---_1LD1RG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LA0RD_0LE0RB_1LF---_1RD1LG_1LC0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_20 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD1LB_1LC1RE_0RF1LF_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LD1RB_1RC1LE_0LF1RF_0LA0RG_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RA0LB_1RE1LB_---0RF_1LB1RC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LA0RB_1LE1RB_---0LF_1RB1LC_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_22 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RD1LB_1RF0LE_1RC0LB_0LC---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LD1RB_1LF0RE_1LC0RB_0RC---_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5364_23 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_0RE0RG_1RA1RF_---1RE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RB_0LE0LG_1LA1LF_---1LE_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5364_24 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE1LB_---0RF_1LB1RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA0RB_1LE1RB_---0LF_1RB1LF_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
