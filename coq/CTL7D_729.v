(* CTL7D_729.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 729) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RG_1LA0LA_1RB---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LG_1RA0RA_1LB---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_01 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LD1LB_1RA1LD_1LG1RF_0RD0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1RD1RB_1LA1RD_1RG1LF_0LD0LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_02 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LF0LD_1LE---_1LA0LC_1RG0RA_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1RF0RD_1RE---_1RA0RC_1LG0LA_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_729_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_---0RD_1RG0RE_0LF1LG_1RD0LD_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_---0LD_1LG0LE_0RF1RG_1LD0RD_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0LA1LE_1LD0RF_0LA0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LF_0RA1RE_1RD0LF_0RA0LG_0LB1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_05 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_729_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RG_1RE1RB_1LB0RF_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LG_1LE1LB_1RB0LF_1RA1RB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_729_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_0LG0LA_0RB0LD_1RD1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LF_0RG0RA_0LB0RD_1LD1RD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_729_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LF_1LA---_1LA0LC_0LG0RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0RF_1RA---_1RA0RC_0RG0LA_1LE1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RD_1LG1LE_1RF0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0LD_1RG1RE_1LF0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LB_1LA---_0LF1LE_1RA0LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RB_1RA---_0RF1RE_1LA0RG_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0LF_1RE0LA_1RF0RA_1LD1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0RF_1LE0RA_1LF0LA_1RD1RC_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0LA1LA_1RF0LA_0LD0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0RA1RA_1LF0RA_0RD0RE_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RA1LA_0RF0LA_0LD---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LA1RA_0LF0RA_0RD---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_14 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LE0RE_1LB0LB_0RD0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RE0LE_1RB0RB_0LD0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_15 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1RA_1LA0LD_0LF0LA_1RG---_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1LA_1RA0RD_0RF0RA_1LG---_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_16 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1RF_---1LA_1LB1LD_1RG1RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD1LF_---1RA_1RB1RD_1LG1LA_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_17 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1RB_1LA0LA_1RG1LF_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1LB_1RA0RA_1LG1RF_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_18 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD1LF_---0LA_1LB1LG_1RB1RG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1RD1RF_---0RA_1RB1RG_1LB1LG_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_19 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LD1LC_1RF0LE_0LD1LE_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0RD1RC_1LF0RE_0RD1RE_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_20 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LF1LD_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RF1RD_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_21 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1RF_1LD1RA_1RC0LA_0RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD1LF_1RD1LA_1LC0RA_0LE0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_0LF1LA_1RF0LA_0LD1RB_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD---_0RF1RA_1LF0RA_0RD1LB_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_23 : ~halts (TM_from_str "1RB0LF_0LB0LC_1LD0LG_1RE1LD_1RC1LA_1RE0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0RC_1RD0RG_1LE1RD_1LC1RA_1LE0RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_729_24 : ~halts (TM_from_str "1RB0LF_0LC0LD_0RE1RD_1LE0RA_1RF1LD_1LD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RD_0LE1LD_1RE0LA_1LF1RD_1RD1LG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
