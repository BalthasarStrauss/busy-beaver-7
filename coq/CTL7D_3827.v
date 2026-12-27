(* CTL7D_3827.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3827) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_00 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD0RE_0LE---_1LG0LF_0RD0RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD0LE_0RE---_1RG0RF_0LD0LA_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_01 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD1RB_1LE0LF_1RA0LD_1RB1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD1LB_1RE0RF_1LA0RD_1LB1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_02 : ~halts (TM_from_str "1RB0RE_1LB1RC_---0RD_1RE0LE_1RF1RA_1LG0LD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_---0LD_1LE0RE_1LF1LA_1RG0RD_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3827_03 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LD_1RE0LG_0RF0LE_0LD1RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0RD_1LE0RG_0LF0RE_0RD1LA_0RC1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_04 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1RC_0LE0LC_1RF1RA_0RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1LC_0RE0RC_1LF1LA_0LA1RG_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD1LC_1LE1LB_0RF0LB_1RA1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD1RC_1RE1RB_0LF0RB_1LA1LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LF0LD_0LE0LC_1RA0RE_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RF0RD_0RE0RC_1LA0LE_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_0LE1LE_1LF0LB_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_0RE1RE_1RF0RB_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LB0LF_0RA1LA_0RD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1RB0RF_0LA1RA_0LD0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RF1LD_1RA0LD_1RD1LA_0RE0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LF1RD_1LA0RD_1LD1RA_0LE0LG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3827_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RE1LD_1LC0LD_---1RF_0RG0LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LE1RD_1RC0RD_---1LF_0LG0RB_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1RE0LG_1LF1RG_0LA1RA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---0RD_1LE0RG_1RF1LG_0RA1LA_0LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3827_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_---1LD_1RA0LD_1RG1LF_1RA0RC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---1RD_1LA0RD_1LG1RF_1LA0LC_0LF1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD1RD_0RF0LE_1LD0LC_1LE1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD1LD_0LF0RE_1RD0RC_1RE1LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LE0LD_1LB---_1RF0RG_0LA0RA_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RE0RD_1RB---_1LF0LG_0RA0LA_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1RA0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1LA0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_16 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LB0LD_1LE0LG_0RB1LE_1RA1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RB0RD_1RE0RG_0LB1RE_1LA1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LF1LD_1LE0LC_1RA0LD_---1LG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1RF1RD_1RE0RC_1LA0RD_---1RG_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1LE1LF_1LB0RA_1LG0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA0RD_1RE1RF_1RB0LA_1RG0LC_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RE1LD_0LB0LC_1LF1RA_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LE1RD_0RB0RC_1RF1LA_---1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LA1LD_0RE1LE_1LC0LE_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RA1RD_0LE1RE_1RC0RE_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_21 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RA0RG_1LA---_0RD0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1LA0LG_1RA---_0LD0LG_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1RD_1LE0RC_0LF0LE_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1LD_1RE0LC_0RF0RE_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE1LD_1LB1RF_1RF0LB_0RA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE1RD_1RB1LF_1LF0RB_0LA0LD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3827_24 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LB1LC_1RF0RC_1RC0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_1RB1RC_1LF0LC_1LC0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
