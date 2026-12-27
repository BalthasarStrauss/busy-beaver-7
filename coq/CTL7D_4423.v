(* CTL7D_4423.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4423) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_00 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD1LC_0RE1LB_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_0RD1RC_0LE1RB_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LF_0LE1LG_1LA1RE_0RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RF_0RE1RG_1RA1LE_0LA0LD_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LE1RD_1LA1LD_0RA0LF_0LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0RE1LD_1RA1RD_0LA0RF_0RE0RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_03 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RF_1RE1LE_0LA0LE_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB0LF_1LE1RE_0RA0RE_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LG1RE_1LA1RF_0RD1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA1RC_1RG1LE_1RA1LF_0LD1LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_05 : ~halts (TM_from_str "1RB0LE_1LC0LC_1LD0LB_0RA1RD_1RE1RF_0RF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1RD0RB_0LA1LD_1LE1LF_0LF1LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LB_1RE---_0RB0RG_0LF1LB_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RB_1LE---_0LB0LG_0RF1RB_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_07 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LE1LA_0RC1RF_1RC---_0RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RE1RA_0LC1LF_1LC---_0LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_08 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LG_0LE---_1LF1LC_0RA0LB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0RG_0RE---_1RF1RC_0LA0RB_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1LE0LG_1RE1RA_---0RE_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RC_1RE0RG_1LE1LA_---0LE_0RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_---1RC_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0LD_---1LC_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_0LE---_1LA0LG_1LE1LF_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_0RE---_1RA0RG_1RE1RF_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4423_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_1LE0LC_0LF1LC_0RA---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_1RE0RC_0RF1RC_0LA---_0LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4423_13 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0RA_1LE0RF_1LA0LD_1LG---_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0LA_1RE0LF_1RA0RD_1RG---_1RE1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF0RD_1LE0LD_1RB---_1LA0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF0LD_1RE0RD_1LB---_1RA0LB_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_15 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RA0LE_---1LA_1LB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LB_0LA0RE_---1RA_1RB0LG_1LF0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_16 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1RA1LB_1LG---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1LA1RB_1RG---_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA1LD_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA1RD_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_18 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0LF---_1RC1LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0RF---_1LC1RB_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_19 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1RD1LE_1RC1LF_0LC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1LD1RE_1LC1RF_0RC---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_20 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA---_---0LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA---_---0RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_21 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA0LB_---1LC_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA0RB_---1RC_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_22 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LF_1LF0LE_1LD0LB_1RF1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD0RF_1RF0RE_1RD0RB_1LF1LA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_23 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LC_1LA0LE_0LF1LC_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RC_1RA0RE_0RF1RC_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4423_24 : ~halts (TM_from_str "1RB0RD_1LC1RB_0RC1LD_1RE1LF_0RB1RA_0LC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0LC1RD_1LE1RF_0LB1LA_0RC1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
