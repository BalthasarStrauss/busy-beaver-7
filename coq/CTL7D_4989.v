(* CTL7D_4989.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4989) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB1RF_1RG1LA_1LB0LA_0RB1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB1LF_1LG1RA_1RB0RA_0LB1LA_---0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_01 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RG_---1RB_1LF0LF_0LA1RF_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LG_---1LB_1RF0RF_0RA1LF_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LD1RD_0RG0LA_0LF0RC_1LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0RD1LD_0LG0RA_0RF0LC_1RA0RF_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_03 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RE_1LA0RG_0LA0LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LE_1RA0LG_0RA0RC_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_04 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LD1LC_1RE0LE_1RA0LF_---0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_0RD1RC_1LE0RE_1LA0RF_---0LG_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_05 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_0LE0RF_0RE1LA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_0RE0LF_0LE1RA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_0LB1RB_0LA1LE_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_0RB1LB_0RA1RE_1RB1RG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1RB_1RE0LF_1LA1RD_1RD0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1LB_1LE0RF_1RA1LD_1LD0RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_1LB0LG_1LC0LA_---1LD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_1RB0RG_1RC0RA_---1RD_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_09 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LE1RE_0LA1LE_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RE1LE_0RA1RE_1RG0RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_10 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RC_1RE0RE_1LA0LA_0RG0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LC_1LE0LE_1RA0RA_0LG0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_11 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1LC_0RE1RD_1LA1RE_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD1RC_0LE1LD_1RA1LE_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LA_0RA1RD_1RF0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RA_0LA1LD_1LF0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_0RA1RD_1RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_0LA1LD_1LB0RG_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LB1RD_1RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RB1LD_1LB0RG_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_15 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LF1RD_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RF1LD_1LB1RG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_16 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB0RE_1RB1LE_1LG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB0LE_1LB1RE_1RG---_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_17 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA1LB_1RB0RA_0LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA1RB_1LB0LA_0RC1RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4989_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1RB1LG_1RF1RE_1RC0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RB_1LB1RG_1LF1LE_1LC0RA_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_19 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LB_1RE0LA_1RB1LA_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RB_1LE0RA_1LB1RA_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_20 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_1RC0LF_---1RC_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_1LC0RF_---1LC_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_21 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RC0LD_1RD0RE_1RA0RB_---0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0LC0RD_1LD0LE_1LA0LB_---0RG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4989_22 : ~halts (TM_from_str "1RB1LF_1LC1LF_1LD0LC_1RE0LA_0RA1RD_1RF0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_1RD0RC_1LE0RA_0LA1LD_1LF0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_23 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LD1LD_1LE0LB_1RF0LC_---0RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0RD1RD_1RE0RB_1LF0RC_---0LG_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4989_24 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LC0LA_0RB0RF_1LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LE1RD_1RC0RA_0LB0LF_1RG0RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
