(* CTL7D_4318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_00 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LG_1RE0LF_1LD1RA_1LD0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RG_1LE0RF_1RD1LA_1RD0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_01 : ~halts (TM_from_str "1RB0LA_0LC0RE_---1LD_1LA1LB_1RG0LF_1LE1LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_---1RD_1RA1RB_1LG0RF_1RE1RF_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_02 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0LG_1RE0RG_1LF0LD_1LG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0RG_1LE0LG_1RF0RD_1RG0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_03 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD0RA_1LE0LE_0LF0LD_1RF1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD0LA_1RE0RE_0RF0RD_1LF1LG_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_04 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD---_1RE0RG_1LF0RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_0RD---_1LE0LG_1RF0LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD1RG_1LE---_0LF1LF_1LA1LE_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1LD1LG_1RE---_0RF1RF_1RA1RE_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC0LE_0RF1RG_1LA1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC0RE_0LF1LG_1RA1LF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_07 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RA_1LE0LD_0LF0LE_1RF0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LA_1RE0RD_0RF0RE_1LF0LC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_08 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD---_1LE0LE_1RF0LD_1RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD---_1RE0RE_1LF0RD_1LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4318_09 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RG_0LG0RE_0LF---_1LA0LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LG_0RG0LE_0RF---_1RA0RC_0LB0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_10 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_11 : ~halts (TM_from_str "1RB0LB_0LC1LC_1RE0LD_1LC0LC_0RG0RF_1RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1LE0RD_1RC0RC_0LG0LF_1LE1LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1RE_1LB1LG_1RF0RC_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_0RD1LE_1RB1RG_1LF0LC_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LE0RD_1LF1RC_---1LB_0LG0LF_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_1RE0LD_1RF1LC_---1RB_0RG0RF_1LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_14 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD0LD_1LE0RG_0RE0LF_1LA---_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1LD0RD_1RE0LG_0LE0RF_1RA---_1LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_15 : ~halts (TM_from_str "1RB0LB_1LC0RB_1RD0LC_1LE1RA_---1LF_0LG0LE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_1LD0RC_1RE1LA_---1RF_0RG0RE_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_16 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RF0RD_1RB1RE_1LA1LF_1RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_0LF0LD_1LB1LE_1RA1RF_1LA0RG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4318_17 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1LB1LG_1LA1LE_0RA1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_1RB1RG_1RA1RE_0LA1LA_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_18 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LD_1RE1LC_1RF1RA_---1LB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RD_1LE1RC_1LF1LA_---1RB_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4318_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA0LD_1RA1LE_1LF0RA_1LG0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RA0RD_1LA1RE_1RF0LA_1RG0LF_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_20 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RE_0RD1LA_---1RF_1LF0LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LE_0LD1RA_---1LF_1RF0RG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4318_21 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1LB1RE_0RD0RC_0LE0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LF_1RB1LE_0LD0LC_0RE0LG_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_22 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RD0LD_1RE1LA_0LF0RG_1LC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LD0RD_1LE1RA_0RF0LG_1RC1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4318_23 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RD0RC_1LE1RB_1LA0LE_1LC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1LD0LC_1RE1LB_1RA0RE_1RC0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4318_24 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LG_1LE0RF_1LA1LD_1LC1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RG_1RE0LF_1RA1RD_1RC1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
