(* CTL7D_5024.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5024) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RB1LD_0LE0LC_0RF1RB_1RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LB1RD_0RE0RC_0LF1LB_1LG1LB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RE1LD_0LE0LC_1RE0RF_1LG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LE1RD_0RE0RC_1LE0LF_1RG1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_02 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF0RD_1LC1RE_1LE1RC_1LA0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF0LD_1RC1LE_1RE1LC_1RA0RC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_03 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF1LD_1RE0LC_---1RD_0RA0LG_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF1RD_1LE0RC_---1LD_0LA0RG_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_04 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF1LD_1RE0LC_---1RD_0RA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF1RD_1LE0RC_---1LD_0LA1RF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_05 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RB1LD_0RE0LE_---1RF_1LG1RF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LB1RD_0LE0RE_---1LF_1RG1LF_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_06 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1RE0LB_0RF1RF_1LG0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LA_1LE0RB_0LF1LF_1RG0LC_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LE_0LA1LC_1LF0RB_1LC0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RE_0RA1RC_1RF0LB_1RC0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5024_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RG_1LE0LD_1LF1LB_0RE---_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LG_1RE0RD_1RF1RB_0LE---_0RB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_1RE0LC_1LA0LF_---1LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_1LE0RC_1RA0RF_---1RG_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD0RB_1LA0LE_1RF0LC_1LG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD0LB_1RA0RE_1LF0RC_1RG1LA_---1RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5024_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RG_1LA0LD_1RF1LB_1LE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LG_1RA0RD_1LF1RB_1RE---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5024_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LF_1LE---_0LF0LC_1RA1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1RF_1RE---_0RF0RC_1LA1RG_0LB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_13 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RA_---1LE_1RA1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LA_---1RE_1LA1RF_0RB0RD_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_14 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD1RA_0RA0LE_---1LF_0LG1LE_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD1LA_0LA0RE_---1RF_0RG1RE_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LA1LE_---1LF_1RE0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RA1RE_---1RF_1LE0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_16 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RE_0LA1LD_---1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LE_0RA1RD_---1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_17 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_---1LE_1RD0LF_0RA1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_---1RE_1LD0RF_0LA1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_18 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LA1LE_---0LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RA1RE_---0RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_19 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1RB_1LE1RA_0LF1LF_0LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1LB_1RE1LA_0RF1RF_0RA0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5024_20 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0LE_1LA0LD_1RF1RF_0RG---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0RE_1RA0RD_1LF1LF_0LG---_1LC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5024_21 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_1RF1LC_1LC---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_1LF1RC_1RC---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5024_22 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_1LA0LD_1RF0RG_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_1RA0RD_1LF0LG_0LG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_23 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1RE_1LB1LD_0RB1RC_---1RA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD1LE_1RB1RD_0LB1LC_---1LA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5024_24 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD0LB_1LE0LE_1LA1LD_0RA0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD0RB_1RE0RE_1RA1RD_0LA0RC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
