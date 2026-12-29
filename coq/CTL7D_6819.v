(* CTL7D_6819.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6819) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_0LC1RE_0RB0LG_0RE1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RF1RA_0RC1LE_0LB0RG_0LE1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA1RB_1RE1RC_0RB0RG_---0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA1LB_1LE1LC_0LB0LG_---0RG_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1LD_1RB---_1LE0RB_1RG0LF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1RD_1LB---_1RE0LB_1LG0RF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LA1RD_1RA0RE_0RB0LC_0RC1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RA1LD_1LA0LE_0LB0RC_0LC1RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_04 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_0LE0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_0RE0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_05 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RC_1LA0RE_1LG1RD_0LE0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0LC_1RA0LE_1RG1LD_0RE0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_06 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LC0LD_0LE1LD_1RF---_0RG0RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RC0RD_0RE1RD_1LF---_0LG0LF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_07 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD---_1LE0RB_1LA1LD_0LG0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD---_1RE0LB_1RA1RD_0RG0LB_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6819_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1LE0RD_0LB0RA_1LA1LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1RE0LD_0RB0LA_1RA1RD_1RG0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LF_1LE0RB_0RD0LA_1LE0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RF_1RE0LB_0LD0RA_1RE0RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_10 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD0RD_1LE0LG_0RF1LC_---1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD0LD_1RE0RG_0LF1RC_---1LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_11 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD0RD_1LE0LG_1RB1LC_---1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD0LD_1RE0RG_1LB1RC_---1LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6819_12 : ~halts (TM_from_str "1RB1LG_1LC---_0LE1LD_1LE0LA_0LF0LC_1RF1RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0RE1RD_1RE0RA_0RF0RC_1LF1LA_1RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6819_13 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LA0LD_0LE0LD_1RF---_0RF1RC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1RA0RD_0RE0RD_1LF---_0LF1LC_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6819_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_---0RD_1RC1RE_1RF1RA_1LA0LE_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---0LD_1LC1LE_1LF1LA_1RA0RE_0LD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA0RF_1RC1RD_0RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0RC_1RA0LF_1LC1LD_0LA0RF_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_16 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1RD_1RF0RB_1LD1LC_---1RA_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1LD_1LF0LB_1RD1RC_---1LA_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_17 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1RD_1RF0RB_1LD1LC_---1RA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1LD_1LF0LB_1RD1RC_---1LA_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6819_18 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD1LC_1RA0LC_---1RF_1RC0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD1RC_1LA0RC_---1LF_1LC0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_19 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD0LF_0LE0RE_1LF0LG_1RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD0RF_0RE0LE_1RF0RG_1LC0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6819_20 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LD1LD_1LA0RE_0LF0RF_0LG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RD1RD_1RA0LE_0RF0LF_0RG---_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LD1LE_1RA1LB_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RD1RE_1LA1RB_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_22 : ~halts (TM_from_str "1RB1RA_0RC0RC_1LD0RB_0LD0LE_1RF1LE_1RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LC_1RD0LB_0RD0RE_1LF1RE_1LG0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6819_23 : ~halts (TM_from_str "1RB1RA_0RC1RF_0LD1LC_0LE0RF_1LA1LC_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_0RD1RC_0RE0LF_1RA1RC_0LA1LG_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6819_24 : ~halts (TM_from_str "1RB1RA_1LB0LC_0LD1RD_0RE0RA_1RF0RG_1LA---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0RC_0RD1LD_0LE0LA_1LF0LG_1RA---_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
