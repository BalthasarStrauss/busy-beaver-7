(* CTL7D_4420.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4420) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RD_0LA0LE_1LF1LD_0RG1RC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LD_0RA0RE_1RF1RD_0LG1LC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1LG_1RD0RA_1LE1LF_0LC---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1RG_1LD0LA_1RE1RF_0RC---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD0LE_0RE0LA_1LF1LA_0LG1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0LD0RE_0LE0RA_1RF1RA_0RG1RC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_03 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_0RE1LF_1LC0RF_0LA1LB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_0LE1RF_1RC0LF_0RA1RB_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD1RE_1LE1RF_1RA---_1RE1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD1LE_1RE1LF_1LA---_1LE1RG_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RA_0LA0RC_1LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LA_0RA0LC_1RC1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_06 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RE_---1RE_1LB1RC_0LF1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0LE_---1LE_1RB1LC_0RF1RG_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LC_0LE0RB_1RA0LG_1RE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RC_0RE0LB_1LA0RG_1LE1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_08 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RA1LD_0LE0LC_0LB0LG_1RF1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0LA1RD_0RE0RC_0RB0RG_1LF1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_09 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LC0RD_0RA1LE_1RA0RE_---1LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1RC0LD_0LA1RE_1LA0LE_---1RG_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4420_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_0LE1RG_0LF1LE_1LA0LA_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_0RE1LG_0RF1RE_1RA0RA_0LF1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_0LE1LA_0RF1LC_1LE1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_0RE1RA_0LF1RC_1RE1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF1RD_---0LE_0LC0LE_1LA0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF1LD_---0RE_0RC0RE_1RA0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_14 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_1LA0LE_1LF1LE_1LG---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_1RA0RE_1RF1RE_1RG---_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_15 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RF1LD_1LE0RD_1LF1RA_1LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1LF1RD_1RE0LD_1RF1LA_1RG---_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_16 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RD_0LG0LF_1RA1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE1LD_0RG0RF_1LA1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_17 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LB1RF_1LE0LA_0LF---_0RG0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RB1LF_1RE0RA_0RF---_0LG0RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_18 : ~halts (TM_from_str "1RB0RE_0LC0LB_0RD1LD_1RA1LF_0LF0RA_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_0LD1RD_1LA1RF_0RF0LA_1RG---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4420_19 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_0LD1LE_0RA1RE_1LD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD0RB_0RD1RE_0LA1LE_1RD1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_20 : ~halts (TM_from_str "1RB0RF_1RC0LF_0LD1RG_0LG1RE_0RF---_1LD0LA_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0RD1LG_0RG1LE_0LF---_1RD0RA_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4420_21 : ~halts (TM_from_str "1RB0RG_0LB0LC_1LD1LF_0LE1LF_1LA---_1RA0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0RC_1RD1RF_0RE1RF_1RA---_1LA0RE_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_22 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0LA_0RE0LE_1LG1RF_1RC0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0RA_0LE0RE_1RG1LF_1LC0LF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_23 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_1RB1LF_0LA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_1LB1RF_0RA1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4420_24 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_0RG0LE_0LA1LE_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_0LG0RE_0RA1RE_0LG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
