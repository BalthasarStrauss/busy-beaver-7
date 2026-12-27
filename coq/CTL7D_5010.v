(* CTL7D_5010.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5010) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LF1RA_1LE0RG_1RF1LD_0LE0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RF1LA_1RE0LG_1LF1RD_0RE0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LB_1LE1RB_1RF0LC_---1RE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RB_1RE1LB_1LF0RC_---1LE_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LD_1RE1LC_0RF1RA_---0LC_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RD_1LE1RC_0LF1LA_---0RC_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5010_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF1LD_1LE1LA_0LF---_1RC1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF1RD_1RE1RA_0RF---_1LC1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5010_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF1LD_1LE1LA_1LC---_1RC1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF1RD_1RE1RA_1RC---_1LC1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5010_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE0RF_1LC---_1LA1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE0LF_1RC---_1RA1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_06 : ~halts (TM_from_str "1RB0LB_1LC1RB_0RF0LD_1LA0LE_1RC1RG_0RA1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_0LF0RD_1RA0RE_1LC1LG_0LA1LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_07 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RE0LD_1LB0LA_0RF1RE_1RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LE0RD_1RB0RA_0LF1LE_1LC0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5010_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA0LD_1RA1LE_1LF0RA_---0RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RA0RD_1LA1RE_1RF0LA_---0LG_1RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_09 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RE0LD_1LC1LE_1LD1RA_0RE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LE0RD_1RC1RE_1RD1LA_0LE0LG_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_10 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RA1LD_1LE0LG_1LF---_1LG0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LA1RD_1RE0RG_1RF---_1RG0LG_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_11 : ~halts (TM_from_str "1RB0LB_1RC---_1RD1LE_1LC0RF_0RA1LD_0RE1RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1LD1RE_1RC0LF_0LA1RD_0LE1LG_0RC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_12 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LD0RC_1RE0LD_1RF1RB_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RD0LC_1LE0RD_1LF1LB_1RB0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LA0RF_0LE1LD_1RB1LG_1RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RA0LF_0RE1RD_1LB1RG_1LG0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_14 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0RB_1LE0LE_1RC1LF_1LD0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LG_1LD0LB_1RE0RE_1LC1RF_1RD0LE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_15 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0RB_0RE0RG_0RF1RC_1LA1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0LB_0LE0LG_0LF1LC_1RA1LF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_16 : ~halts (TM_from_str "1RB0LC_0LA1LG_1LD1LC_1RE1LA_1LB0RF_1RD0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RG_1RD1RC_1LE1RA_1RB0LF_1LD0LC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_17 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LC_0RE1LG_1LA0RF_1RG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_0RD1RC_0LE1RG_1RA0LF_1LG0RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_18 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_1RE0LA_1RF0RD_1LG1RD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RE1RD_1LE0RA_1LF0LD_1RG1LD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_19 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RF1LA_1RE0RF_0RF---_1LC1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LF1RA_1LE0LF_0LF---_1RC1LG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_20 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1LD_0RG1RF_1RC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1RD_0LG1LF_1LC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_21 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1RB_0RG1RF_1LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1LB_0LG1LF_1RC0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5010_22 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1RB_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1LB_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5010_23 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE0LB_1LA0LE_1RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE0RB_1RA0RE_1LB0LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5010_24 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE0LB_1LA0LE_1RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE0RB_1RA0RE_1LB1LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
