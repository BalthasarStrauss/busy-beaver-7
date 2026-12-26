(* CTL7D_1527.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1527) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1527_00 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1LA_0LE0RD_0LA1LG_1LD0LE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0LD1RA_0RE0LD_0RA1RG_1RD0RE_0RC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LE0LD_0LF1LE_1RG0LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RE0RD_0RF1RE_1LG0RF_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_02 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RG_1LE0RF_1LF0LE_0LA1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LG_1RE0LF_1RF0RE_0RA1RF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LC_1RE1LF_1LD1RG_0RB0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD1RC_1LE1RF_1RD1LG_0LB0RB_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_04 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_1RF0LE_---1LC_0LG1LF_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_1LF0RE_---1RC_0RG1RF_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1527_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RC_0LE0LC_1LF1RA_0RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LC_0RE0RC_1RF1LA_0LB1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LG_---1LE_1LF1RB_0LB0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RG_---1RE_1RF1LB_0RB0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RD_0LB0LE_1LB1LC_0RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LD_0RB0RE_1RB1RC_0LC1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_08 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD1RC_0LB0RA_1LF0LF_0LG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1LD1LC_0RB0LA_1RF0RF_0RG---_1RC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RD_1LF0LE_1LD0LD_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LD_1RF0RE_1RD0RD_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LG_0LE---_0LG1LA_0LD1LE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD1RG_0RE---_0RG1RA_0RD1RE_1LA1RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_11 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1LA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1RA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_12 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1RA_1LE0LD_1LB1LE_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD1LA_1RE0RD_1RB1RE_1LA0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_13 : ~halts (TM_from_str "1RB0RF_1RC1RA_1RD---_1LE0LF_0RD1LD_1RA0LG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1LD---_1RE0RF_0LD1RD_1LA0RG_1LC1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RE_1LF0LE_1RF0LB_1RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LE_1RF0RE_1LF0RB_1LA0RD_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_15 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1RD_1LE---_0LF0LB_1RF1LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LC1LD_1RE---_0RF0RB_1LF1RA_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1527_16 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LF1RD_1LE---_0RF0LB_1RA0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RF1LD_1RE---_0LF0RB_1LA0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_17 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RC1LB_0LB1RE_1RF0RD_0LE1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1LC1RB_0RB1LE_1LF0LD_0RE1LA_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_18 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RG_1LE0LC_1LF1LD_1RF0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LG_1RE0RC_1RF1RD_1LF0RC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_19 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LA_1LE1RF_1RE0LD_1LC0RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RA_1RE1LF_1LE0RD_1RC0LA_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_20 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1LC1LF_1LF0LD_1RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1RC1RF_1RF0RD_1LB0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_21 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC---_1LF0LC_1LG0LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD1RE_1RC---_1RF0RC_1RG0RF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_22 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1LE_0LE0RE_1RF0LC_0RB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1RE_0RE0LE_1LF0RC_0LB1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_23 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1RA_1LE1LA_1RF0LD_---0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1LA_1RE1RA_1LF0RD_---0LG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1527_24 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD0LF_0LE1RA_0LE1LF_1LC0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD0RF_0RE1LA_0RE1RF_1RC0RC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
