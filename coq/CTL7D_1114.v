(* CTL7D_1114.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1114) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA1LA_0LD0LF_0LG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA1RA_0RD0RF_0RG0RA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA1LD_0LD0LG_0LC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA1RD_0RD0RG_0RC1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA1LD_0LD0LG_0RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA1RD_0RD0RG_0LC1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RF_1LA1LD_0LD0LG_0RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LF_1RA1RD_0RD0RG_0LC1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LD_1LA1RB_1LA0LA_1RG0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0RD_1RA1LB_1RA0RA_1LG0LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LD_1LA1RG_0RC0LA_0RE---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0RD_1RA1LG_0LC0RA_0LE---_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0RD_1LA0RE_0LA0RG_---1LD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0LD_1RA0LE_0RA0LG_---1RD_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0RE_1LA1LA_1LA0LD_0RC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0LE_1RA1RA_1RA0RD_0LC0LG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1LD_1LA0LB_0LD1LG_0LC0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1RD_1RA0RB_0RD1RG_0RC0LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA---_0LA0LG_1LA0RC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA---_0RA0RG_1RA0LC_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA---_0LA0RG_0LA0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA---_0RA0LG_0RA0RG_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_11 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD1LE_1LE---_1LF0RA_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD1RE_1RE---_1RF0LA_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RD_0LE0RD_1RF0LF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LD_0RE0LD_1LF0RF_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_13 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RD_1LA0LA_1RF0LD_---1LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LD_1RA0RA_1LF0RD_---1RE_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RE_1LA0LC_1LF0RG_0LD---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LE_1RA0RC_1RF0LG_0RD---_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1114_15 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA1RB_1RF0LE_0RD1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA1LB_1LF0RE_0LD1LE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_16 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_1LE1RB_1RD0LA_0LE0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LF_1RE1LB_1LD0RA_0RE0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_17 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_1LE1RB_1RD0LA_1LB0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LF_1RE1LB_1LD0RA_1RB0LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_18 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_1LE1RB_1RD0LA_1LG0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LF_1RE1LB_1LD0RA_1RG0LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_19 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD---_0LE0LD_1RE1LF_1LD1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD---_0RE0RD_1LE1RF_1RD1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_20 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0LC_1LE---_1LF0RA_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0RC_1RE---_1RF0LA_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_21 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1LE_1LE---_1LF0RA_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1RE_1RE---_1RF0LA_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_22 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1RB_1RE1LF_1LA1RF_---0LA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1LB_1LE1RF_1RA1LF_---0RA_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1114_23 : ~halts (TM_from_str "1RB1LE_1LB0LC_0LD0LB_1RE1LF_1RE0RF_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_0RD0RB_1LE1RF_1LE0LF_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1114_24 : ~halts (TM_from_str "1RB1LE_1LB0LC_1LA1RD_1RE0RG_1RC1LF_0RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1RA1LD_1LE0LG_1LC1RF_0LA0RE_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
