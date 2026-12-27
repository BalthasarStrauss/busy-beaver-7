(* CTL7D_4954.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4954) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4954_00 : ~halts (TM_from_str "1RB0LD_1LC0LC_0RA1LB_1RE0LA_0RF1RG_1LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_0LA1RB_1LE0RA_0LF1LG_1RD0LA_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_01 : ~halts (TM_from_str "1RB0LD_1LC0LC_1LA1LD_1LE0RE_1RF1LG_1LF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_1RA1RD_1RE0LE_1LF1RG_1RF1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_02 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD1LD_1RE0LC_0RF0LD_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD1RD_1LE0RC_0LF0RD_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_03 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1RD_1LA1RE_1LF1RC_0RD1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_---1LD_1RA1LE_1RF1LC_0LD1RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4954_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LC_1RE0LG_0RF0RA_1LD---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RC_1LE0RG_0LF0LA_1RD---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4954_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LC_1RE0LG_0RF1LG_1LD---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RC_1LE0RG_0LF1RG_1RD---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4954_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LE1RD_1LA1LE_1LG1RF_0RC1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RE1LD_1RA1RE_1RG1LF_0LC1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RD1LD_1LA0LF_1RB1RF_1LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LD1RD_1RA0RF_1LB1LF_1RG1LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_09 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LD1LC_0LE0LA_1RE0RF_0RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_1RD1RC_0RE0RA_1LE0LF_0LB0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4954_10 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LD0LC_1RE0LF_0RA1RD_0LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_1RD0RC_1LE0RF_0LA1LD_0RG0LA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1RF0LE_1LD0LA_0RF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RA1LC_1LF0RE_1RD0RA_0LF1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_12 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LD_1RE0LA_0RB0RG_1LF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RD_1LE0RA_0LB0LG_1RF0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_13 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LB0RA_0LE1LD_1RF1LE_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1RB0LA_0RE1RD_1LF1RE_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_14 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD1LC_1LE1LD_0LF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD1RC_1RE1RD_0RF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_15 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD1LC_1LE1LD_0LF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD1RC_1RE1RD_0RF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_16 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_1RE1LA_0LF---_0RB1RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LB_1LE1RA_0RF---_0LB1LG_0LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_17 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_1RE1LA_0RF0LF_0RB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LB_1LE1RA_0LF0RF_0LB1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_18 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RB_1LE1LA_0LA0LE_1RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD0LB_1RE1RA_0RA0RE_1LF0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_19 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0RE1LA_0LF0LA_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0LE1RA_0RF0RA_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0RE1LA_1LD0LF_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0LE1RA_1RD0RF_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_21 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RA_1LA0LE_0LD1LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LA_1RA0RE_0RD1RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4954_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_0LC0LE_1LD0RC_0RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LF_0RC0RE_1RD0LC_0LG1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4954_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_1LD1LF_0LG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_1RD1RF_0RG---_1LC1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4954_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_1RF1LF_0LG---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_1LF1RF_0RG---_0RE1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
