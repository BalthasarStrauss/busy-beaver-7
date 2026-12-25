(* CTL7D_079.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 79) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LF_0RD1LE_1LB0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RF_0LD1RE_1RB0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_079_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1RA_1LE0LC_0RB0LF_0LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1LA_1RE0RC_0LB0RF_0RE0RA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_02 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RC_0LE0RF_0RB0LF_1LE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LC_0RE0LF_0LB0RF_1RE1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_03 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RC_0LE1RB_0RB0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LC_0RE1LB_0LB0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_04 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RC_0LE1RB_0RB0LF_1LE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LC_0RE1LB_0LB0RF_1RE1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD---_1LE1LG_1LD1LA_1RA1RF_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD---_1RE1RG_1RD1RA_1LA1LF_0RE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD---_1LE1LG_1LD1LA_1RA1RF_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD---_1RE1RG_1RD1RA_1LA1LF_0RE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LA_1RE0RA_1LF0LD_1LD0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RA_1LE0LA_1RF0RD_1RD0RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_09 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1LC_1RF0RE_1RB1RD_1RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1RC_1LF0LE_1LB1LD_1LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RF_---0LE_1RG0LF_1RC0RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LF_---0RE_1LG0RF_1LC0LC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_11 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD0RA_0RE---_1LF0RE_1LB0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD0LA_0LE---_1RF0LE_1RB0RE_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_12 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD1RF_1LE---_0RB0LF_1LA0RA_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD1LF_1RE---_0LB0RF_1RA0LA_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_079_13 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RB_0LE---_1RF0LB_1LF1LA_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LB_0RE---_1LF0RB_1RF1RA_0RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_079_14 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RB_1LE---_1LA0RF_0LB0LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LB_1RE---_1RA0LF_0RB0RF_1RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_079_15 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RB_1LE0LF_1LA1RD_---0LB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LB_1RE0RF_1RA1LD_---0RB_1RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_16 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE0RA_0RD0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LB_0RE0LA_0LD0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_17 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0LF_1RE0RG_1LC---_1LA1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0RF_1LE0LG_1RC---_1RA1RF_1LA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_18 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RE_1LE0LF_0RC1LA_---1LC_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LE_1RE0RF_0LC1RA_---1RC_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_19 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA1RF_1LE0RF_1LA1LE_1RB0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA1LF_1RE0LF_1RA1RE_1LB0RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_20 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LB1LD_0RB---_1RF0LE_1LA0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RB1RD_0LB---_1LF0RE_1RA0LD_1RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_21 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1LD_0RB---_1RF0LE_1LA0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1RD_0LB---_1LF0RE_1RA0LD_1RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_22 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD0RC_1LE1LF_1RB0LD_---0LA_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD0LC_1RE1RF_1LB0RD_---0RA_1RE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_23 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD---_1RE0LB_1RG0RF_0RD1RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD---_1LE0RB_1LG0LF_0LD1LD_0RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_079_24 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD1RF_1LE---_0LA0LB_1RD1RB_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD1LF_1RE---_0RA0RB_1LD1LB_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
