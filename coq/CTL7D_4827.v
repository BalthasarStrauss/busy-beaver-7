(* CTL7D_4827.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4827) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_00 : ~halts (TM_from_str "1RB1LD_1RC1RD_1RD---_1RE0RC_1LF0RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1LD---_1LE0LC_1RF0LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LF_0LC1LA_1RG1LC_---1LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RF_0RC1RA_1LG1RC_---1RE_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_0RG1LE_0LA0RD_1LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LF_0LG1RE_0RA0LD_1RD0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0RA_---0LE_0LF0LG_1LB1RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0LA_---0RE_0RF0RG_1RB1LB_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4827_04 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD0RD_1RE0RF_1LA0LA_0RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0RD0LD_1LE0LF_1RA0RA_0LG1LB_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_05 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_0LE0LA_1RF0LA_0LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_0RE0RA_1LF0RA_0RG0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_06 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_0LE1RA_1RF0LA_0LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_0RE1LA_1LF0RA_0RG0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_07 : ~halts (TM_from_str "1RB1LE_0LC1RF_---1RD_1LA1RB_1LA0LA_0RB0RG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_---1LD_1RA1LB_1RA0RA_0LB0LG_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_08 : ~halts (TM_from_str "1RB1LE_0LC1RG_---1RD_1LA1RD_1LF0LA_1RB1RF_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---1LD_1RA1LD_1RF0RA_1LB1LF_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LA1LA_1LF0LA_1RA0LE_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_1RA1RA_1RF0RA_1LA0RE_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1LA---_1LF0LA_1LG1LF_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_1RA---_1RF0RA_1RG1RF_0LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1LA---_1RF0LA_1LG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_1RA---_1LF0RA_1RG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0LA_1LA1RF_0LA1LA_---1RG_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0RA_1RA1LF_0RA1RA_---1LG_0RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_13 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0RF_1LE1RD_0LA0LE_0RG---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0LF_1RE1LD_0RA0RE_0LG---_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_1LA0LG_1RF1RD_---1LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_1RA0RG_1LF1LD_---1RG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_15 : ~halts (TM_from_str "1RB1LE_0RC1LA_0RD1RD_1LA1RF_0LF1LG_1RC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0LD1LD_1RA1LF_0RF1RG_1LC0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_16 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LA_1RE1RC_1LB0LG_---1LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RA_1LE1LC_1RB0RG_---1RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_17 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1RC_1LA0LF_0LC1LG_1RB0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD1LC_1RA0RF_0RC1RG_1LB0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_18 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RA_1LE1LD_1LF1LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LA_1RE1RD_1RF1RF_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_19 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_0LA0RA_0LF0LE_1LA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_0RA0LA_0RF0RE_1RA1RE_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_20 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LC0RG_1LA0LF_---1LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1RC0LG_1RA0RF_---1RG_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_21 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1RC0RG_1LA0LF_---1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1LC0LG_1RA0RF_---1RG_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_22 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1RB_0LA---_1LF0LE_0LA1LE_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1LB_0RA---_1RF0RE_0RA1RE_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_23 : ~halts (TM_from_str "1RB1LE_1LC0LA_---1LD_1LA0RC_0RF0LG_0RA1RE_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_---1RD_1RA0LC_0LF0RG_0LA1LE_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4827_24 : ~halts (TM_from_str "1RB1LE_1LC0LA_1RD1LB_0RF0RE_1LG0LC_1LC1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_1LD1RB_0LF0LE_1RG0RC_1RC1LF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
