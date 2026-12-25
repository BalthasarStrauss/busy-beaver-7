(* CTL7D_540.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 540) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_00 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_540_01 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA1LA_1RF0LE_1RB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LE_1RA1RA_1LF0RE_1LB0LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_02 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA1RG_1RF0LF_---1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA1LG_1LF0RF_---1RG_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_1RD1RG_0RE1RE_1LF1RC_1LA---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1LD1LG_0LE1LE_1RF1LC_1RA---_0RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1LA_0LC0LE_1RF0RC_---1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1RA_0RC0RE_1LF0LC_---1LG_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_05 : ~halts (TM_from_str "1RB0LA_1LC---_0RA1RD_1RC1RE_1LF0RD_0LA0LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LA1LD_1LC1LE_1RF0LD_0RA0RG_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_06 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_0LC1LE_0RF0RA_0RD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_0RC1RE_0LF0LA_0LD1LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_540_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0LD_1RE---_1RF1RG_0RF0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0RD_1LE---_1LF1LG_0LF0LB_0RG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_08 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD1LC_0RE1LA_0RF0LF_1RG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD1RC_0LE1RA_0LF0RF_1LG1RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_0LE0LB_1RF1LF_0RA0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---0RD_0RE0RB_1LF1RF_0LA0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_540_10 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC1LE_1RA0LC_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC1RE_1LA0RC_1LG---_0LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_540_11 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0LD_0LC0LD_1RE0RF_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RE0RD_0RC0RD_1LE0LF_0LG0LD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_12 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF1LD_0RB0RE_1RA0LD_1RG1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF1RD_0LB0LE_1LA0RD_1LG1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_13 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0RC_1LE0LF_1LA0LD_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0LC_1RE0RF_1RA0RD_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_14 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_1RE0RG_1LF1LF_0RA1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LA_1LE0LG_1RF1RF_0LA1RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_15 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RD_0RA0LE_0LD0LF_0LG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LD_0LA0RE_0RD0RF_0RG---_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_540_16 : ~halts (TM_from_str "1RB0LA_1RC0RF_1RD0LB_0RE0RB_1LA0RG_1LE0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1LD0RB_0LE0LB_1RA0LG_1RE0RF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_17 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_1LE1RB_0LF0RD_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_1RE1LB_0RF0LD_0RA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_18 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD1RB_0LE0LD_1LA1LE_---0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD1LB_0RE0RD_1RA1RE_---0LG_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1RA_---0RE_0RF1LA_1LF1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0RD1LA_---0LE_0LF1RA_1RF1LG_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_20 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RC0RD_1RE0LF_1RF1RG_1LB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LC0LD_1LE0RF_1LF1LG_1RB1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_21 : ~halts (TM_from_str "1RB0LB_0LC1RD_---1LA_1LE0LF_1RG0LD_1RG1RE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_---1RA_1RE0RF_1LG0RD_1LG1LE_1RC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_22 : ~halts (TM_from_str "1RB0LB_0RC0LD_0RD0LE_0LE0RF_1LF---_0LA1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_0LD0RE_0RE0LF_1RF---_0RA1RG_1LD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_23 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0LE_0LA1LF_1LE1RC_0LG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0RE_0RA1RF_1RE1LC_0RG---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_540_24 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0RA_0LE---_1LF1LD_0LG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0LA_0RE---_1RF1RD_0RG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
