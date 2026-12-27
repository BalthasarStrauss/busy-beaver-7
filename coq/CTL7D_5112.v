(* CTL7D_5112.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5112) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_00 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RF_1LE1RF_0RC1LA_0LG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD0LF_1RE1LF_0LC1RA_0RG0LE_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0LF_1LE0RF_1LA0LD_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0RF_1RE0LF_1RA0RD_1LD1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5112_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_1RA1LD_0RD1LF_1LA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_1LA1RD_0LD1RF_1RA0RB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_1RC1LC_1LD0LF_0LB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LA_1LC1RC_1RD0RF_0RB1RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_04 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RE_1LA0RF_1RG0LF_0LE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LE_1RA0LF_1LG0RF_0RE1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_05 : ~halts (TM_from_str "1RB0LF_0LC0LF_1RD0LC_1RE0RC_1LA0RG_1RB1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RF_1LD0RC_1LE0LC_1RA0LG_1LB1RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RA1LA_1RE---_1RA0RG_1RG0LA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0LA1RA_1LE---_1LA0LG_1LG0RA_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD0RB_1LE1LF_1RC---_1RB0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RD0LB_1RE1RF_1LC---_1LB0RG_1RA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE0RD_1LB1RA_1RF---_0LC1LA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE0LD_1RB1LA_1LF---_0RC1RA_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_09 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0RG_1RE---_1LF1RC_1RE1LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD0LG_1LE---_1RF1LC_1LE1RA_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RA_1LE1RB_0LG0LA_---1LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LA_1RE1LB_0RG0RA_---1RG_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5112_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_0RE0LB_1LF0RF_0LG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_0LE0RB_1RF0LF_0RG---_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5112_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_0RE0LB_1LF1LA_0LG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_0LE0RB_1RF1RA_0RG---_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5112_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1RE1RB_1LA0LG_0LC1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1LE1LB_1RA0RG_0RC1RE_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5112_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1RE1RB_1LA1LG_0LC1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1LE1LB_1RA1RG_0RC1RE_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_15 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RD_1RB---_1RF1LE_1LA0LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LD_1LB---_1LF1RE_1RA0RG_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_16 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD---_0RE0RG_1LF1RA_0LG0RF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD---_0LE0LG_1RF1LA_0RG0LF_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_17 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RB1LD_1RE1RA_1LE0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LB1RD_1LE1LA_1RE0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF1LA_---1RE_1RA1RG_0LA1RB_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF1RA_---1LE_1LA1LG_0RA1LB_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_20 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1RE0RE_1RF0RA_1LG1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1LE0LE_1LF0LA_1RG1RG_1RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5112_21 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RB_0LE0RA_1LF1LD_1LG0LE_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LB_0RE0LA_1RF1RD_1RG0RE_0LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RD---_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LD---_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RA_---1LE_1LB1RA_1LD0LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LA_---1RE_1RB1LA_1RD0RG_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5112_24 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RA_0LA0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LA_0RA0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
