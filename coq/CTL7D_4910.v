(* CTL7D_4910.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4910) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_00 : ~halts (TM_from_str "1RB0LG_1LC---_0RE1RD_0RA1RC_1LF0RE_1LG1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0LE1LD_0LA1LC_1RF0LE_1RG1RG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4910_01 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LD0LC_1RE0LA_0RA1RF_1RE---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RD0RC_1LE0RA_0LA1LF_1LE---_1LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_02 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0RC_1LE0RB_0LF0LC_1LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD0LC_1RE0LB_0RF0RC_1RA0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1RC_1RE---_1LF0LA_0RC1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1LC_1LE---_1RF0RA_0LC1RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA1LD_1LE---_0RF1RE_1LC1LA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA1RD_1RE---_0LF1LE_1RC1RA_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4910_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_0RE1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1RD_1LF1RE_1LF0RC_---0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1LD_1RF1LE_1RF0LC_---0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4910_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF1LD_1LE0LB_1LA0RD_0LD1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF1RD_1RE0RB_1RA0LD_0RD1LA_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_08 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LB_0RF0RE_0RC---_1RA1RC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RB_0LF0LE_0LC---_1LA1LC_0RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4910_09 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RE0LB_1RF---_1RG1RA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LE0RB_1LF---_1LG1LA_0LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RB1LD_0LE0LC_0RF0LB_1RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LB1RD_0RE0RC_0LF0RB_1LG1LB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_11 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_1LE0RE_0RB0LF_0LE1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_1RE0LE_0LB0RF_0RE1RA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_12 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF1LD_1RE0LC_---1RD_0RA0RG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF1RD_1LE0RC_---1LD_0LA0LG_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_13 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD0LB_0RE0LF_1RC1RD_1LA1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RD0RB_0LE0RF_1LC1LD_1RA1RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LB0RA_0LD1RF_0RD1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RB0LA_0RD1LF_0LD1LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD1RD_0RF0RE_1LF---_0LA1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD1LD_0LF0LE_1RF---_0RA1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1RE---_1LF0LA_0RC1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1LE---_1RF0RA_0LC1RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RC_1LG0LE_0RG1LF_0LG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LC_1RG0RE_0LG1RF_0RG---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RC_1LG1LE_1RB1LF_0RD---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LC_1RG1RE_1LB1RF_0LD---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RC_1LG1LE_1RB1LF_1RB---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LC_1RG1RE_1LB1RF_1LB---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LG_1RE---_0RF0RG_1LG0LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RG_1LE---_0LF0LG_1RG0RF_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_21 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0LF_1LE0RC_---1LF_1RA0LE_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0RF_1RE0LC_---1RF_1LA0RE_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4910_22 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RG_1LA0LD_1RF1LG_1LE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LG_1RA0RD_1LF1RG_1RE---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4910_23 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RG_1LA0LD_1RF1LG_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LG_1RA0RD_1LF1RG_1RG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4910_24 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD0LB_1RE0LA_1LF1RC_1LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD0RB_1LE0RA_1RF1LC_1RA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
