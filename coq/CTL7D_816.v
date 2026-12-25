(* CTL7D_816.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 816) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_816_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0RB_1RE0RE_0LF0LE_1RA1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0LB_1LE0LE_0RF0RE_1LA1RE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_01 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD1RC_1RE---_1LB1LA_1LE0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD1LC_1LE---_1RB1RA_1RE0RF_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0LG_1RE1LD_1LB0RD_1LF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0RG_1LE1RD_1RB0LD_1RF0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_03 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---0LE_1LA0LE_0RA1RF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---0RE_1RA0RE_0LA1LF_1RG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_04 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC0RB_0LB0RB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC0LB_0RB0LB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_05 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC0RB_0LB1RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC0LB_0RB1LD_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_06 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC0RB_1RB0LB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC0LB_1LB0RB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_07 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC1RB_1RD0LB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC1LB_1LD0RB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_08 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1LB_1RA0LE_1LD0LD_0RE1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1RB_1LA0RE_1RD0RD_0LE1LF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_09 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RA_0LE0LD_1RE0RB_0LG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LA_0RE0RD_1LE0LB_0RG1RF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_816_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD---_1RE0RA_0LB0LF_0LB1LE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD---_1LE0LA_0RB0RF_0RB1RE_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_11 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LG_1RE1RB_1RF0RD_1LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0RG_1LE1LB_1LF0LD_1RA0RC_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_12 : ~halts (TM_from_str "1RB0RG_1RC1LG_0LD---_0LG1LE_1RA0RF_0LC1LD_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_0RD---_0RG1RE_1LA0LF_0RC1RD_1LE1RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_816_13 : ~halts (TM_from_str "1RB0RG_1RC1LG_0RD1LB_1LE1RA_1RF0LB_---1LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_0LD1RB_1RE1LA_1LF0RB_---1RE_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_14 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD---_0LB1LE_1RF0LF_0LD0LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD---_0RB1RE_1LF0RF_0RD0RB_1LA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_816_15 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD---_1LE1LD_1LF0LB_1RA0LE_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD---_1RE1RD_1RF0RB_1LA0RE_1LF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_16 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RC_---1LE_1RA0LF_0LB1LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD1LC_---1RE_1LA0RF_0RB1RF_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_17 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RF_1RE0LE_0RB0LB_0RA---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD1LF_1LE0RE_0LB0RB_0LA---_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_18 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD1LF_1RE---_0LF0LC_1LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0LD1RF_1LE---_0RF0RC_1RG1RE_1LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_19 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LB_1LF0LE_1LD1LF_0RB0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RB_1RF0RE_1RD1RF_0LB0RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_20 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RC_0LB0LE_0LD0LF_1RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LC_0RB0RE_0RD0RF_1LD1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_816_21 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RF_0LE0LD_1LB1RG_1LD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LF_0RE0RD_1RB1LG_1RD---_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_816_22 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RF_0LE0LD_1LB1RG_1LG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LF_0RE0RD_1RB1LG_1RG---_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_23 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD---_1LE1RG_1LF0LE_1LA1LF_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD---_1RE1LG_1RF0RE_1RA1RF_0LF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_816_24 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0RE_1LE1LC_0RB0LF_0LD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD0LE_1RE1RC_0LB0RF_0RD0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
