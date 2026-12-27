(* CTL7D_5183.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5183) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5183_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE1LF_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE1RF_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5183_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0RG1RE_0RB1RC_0LE0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0LG1LE_0LB1LC_0RE0RB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_02 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1LC_0LA1RE_1RF0RF_1LD0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0RD1RC_0RA1LE_1LF0LF_1RD0LG_0LE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_03 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE1LD_0LA0LA_0LD1RB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE1RD_0RA0RA_0RD1LB_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LG---_0RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_06 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RF_0LE---_0LC0RG_1LG1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LF_0RE---_0RC0LG_1RG1LF_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RA_0LA0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LA_0RA0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_08 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB0RE_0LA0LB_1RF1LB_0RG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB0LE_0RA0RB_1LF1RB_0LG0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RE_1LA0LE_1LA0RA_1LG0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LE_1RA0RE_1RA0LA_1RG0RC_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_10 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA1LD_1LE0RB_0LF0RC_1LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RA1RD_1RE0LB_0RF0LC_1RC0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LE1LD_1LC0LA_1RF1LC_1LC0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RE1RD_1RC0RA_1LF1RC_1RC0LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5183_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0LE_1LB1RF_1LA---_1LD0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0RE_1RB1LF_1RA---_1RD0LG_1RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5183_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LF_1RE0LE_1LF0RA_1LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RF_1LE0RE_1RF0LA_1RA1RB_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE1LD_0RA1RC_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE1RD_0LA1LC_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_15 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE1LD_0RC1RD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE1RD_0LC1LD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_16 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LB1LD_1RE1LG_1RC0RF_1LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RB1RD_1LE1RG_1LC0LF_1RA0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_17 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD0RE_1LD1LB_---1RF_1RA1LD_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD0LE_1RD1RB_---1LF_1LA1RD_1RF0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_0LA0LE_0LF0RF_0LC0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_0RA0RE_0RF0LF_0RC0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_0LF0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_0RF0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_21 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RE_0LA0LE_0LF1LD_0RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LE_0RA0RE_0RF1RD_0LA0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_22 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_0LA0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_0RA0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5183_23 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_0LG0LE_1LB0LF_1LC1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1LE_0RG0RE_1RB0RF_1RC1RE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5183_24 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD1LF_1LB1LE_0LF0LC_0LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_0RD1RF_1RB1RE_0RF0RC_0RC1LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
