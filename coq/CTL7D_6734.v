(* CTL7D_6734.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6734) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_00 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF0LF_0LA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF0RF_0RA0LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_01 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF1LC_1LF0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF1RC_1RF0RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_02 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF1LC_1LF0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF1RC_1RF0LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_03 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF1RF_0LA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF1LF_0RA0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_04 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_1LE1RF_---0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_1RE1LF_---0LG_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_05 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_1RF---_1LB0LA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_1LF---_1RB0RA_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_06 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE0RG_0RE0RF_1LC---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE0LG_0LE0LF_1RC---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_07 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RF_0RD1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LF_0LD1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_08 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RE0LD_1RC1LA_0RE1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LE0RD_1LC1RA_0LE1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_09 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC1RD_0RG1LB_1RF1LA_0RC---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LC1LD_0LG1RB_1LF1RA_0LC---_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_10 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RG1RD_---1LB_1RF1LA_0RF1RC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LG1LD_---1RB_1LF1RA_0LF1LC_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_11 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LB0RD_1RD1RC_0LF1LA_0RD---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RB0LD_1LD1LC_0RF1RA_0LD---_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_12 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LC_0RD0RE_1RF1LA_1LE0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1LD0RC_0LD0LE_1LF1RA_1RE0RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_13 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA0RD_0RA1RE_1LB0RC_0LE0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA0LD_0LA1LE_1RB0LC_0RE0RD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_14 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LB0LD_1RE0LB_0RE1RC_0RD1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RB0RD_1LE0RB_0LE1LC_0LD1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_15 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LB0LD_1RE0RE_0RE1RF_1RC---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RB0RD_1LE0LE_0LE1LF_1LC---_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE0LD_1LA1RD_0RA0LF_1LD---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE0RD_1RA1LD_0LA0RF_1RD---_0RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1LA_0LC1LE_0RF1RD_0RB1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1RA_0RC1RE_0LF1LD_0LB1LF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1RD_0LC1LE_0RF1LA_0RB1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1LD_0RC1RE_0LF1RA_0LB1LF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_19 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF1LA_0LE1RD_0LC1RF_0RB1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LF1RA_0RE1LD_0RC1LF_0LB1RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1RD_1LA1RE_0RF---_1RD0LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1LD_1RA1LE_0LF---_1LD0RD_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6734_21 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_0LE0RE_1RF0RA_1RD0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_0RE0LE_1LF0LA_1LD0LC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6734_22 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LE0RD_1LF0RC_1LF---_1LA1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RE0LD_1RF0LC_1RF---_1RA1RG_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6734_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA0RD_1LE0LD_1LA---_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA0LD_1RE0RD_1RA---_1RF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6734_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_1LE0LD_1LA---_1LF0RB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_1RE0RD_1RA---_1RF0LB_1LC1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
