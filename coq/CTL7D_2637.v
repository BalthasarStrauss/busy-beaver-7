(* CTL7D_2637.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2637) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_00 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RG_1LE0RF_1RB0LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LG_1RE0LF_1LB0RF_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE1RF_1RC1LC_---1LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE1LF_1LC1RC_---1RB_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0LF_1LA0LC_1RF0LA_1RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0RF_1RA0RC_1LF0RA_1LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2637_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LG_1LA0RG_0RF1RB_1LD---_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0RG_1RA0LG_0LF1LB_1RD---_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_04 : ~halts (TM_from_str "1RB0LE_1LC---_1LE1RD_0RC1LA_1RF0LD_0RC1LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RE1LD_0LC1RA_1LF0RD_0LC1RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1RG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1LG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF1LD_1RE---_1LA0RF_0LG1RE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF1RD_1LE---_1RA0LF_0RG1LE_1LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_07 : ~halts (TM_from_str "1RB0LE_1LC0RB_0RC0LD_1RA1LA_1LF0LC_1RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0LC0RD_1LA1RA_1RF0RC_1LA1RG_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LE1RD_1RB1LF_1LA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RE1LD_1LB1RF_1RA0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA1LE_1RF0LG_1RG1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_---0RD_1RA1RE_1LF0RG_1LG1RA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2637_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0LC_0LE0RA_---1LC_1RG0RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD0RC_0RE0LA_---1RC_1LG0LC_1LA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0LD_1LE0LF_1RD1LA_1LC1RE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---0RD_1RE0RF_1LD1RA_1RC1LE_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_12 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LA1LD_1RD1RA_0LF0RB_0LG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0RA1RD_1LD1LA_0RF0LB_0RG0LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_13 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD0RF_0LE0LA_1RA0LA_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1RD0LF_0RE0RA_1LA0RA_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_14 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0RG_1LE0LG_1RF1LD_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_0LD0LG_1RE0RG_1LF1RD_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_15 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RF_1LB0LE_0LD0RB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LF_1RB0RE_0RD0LB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_16 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0LB_0RE0RB_1LA1RB_---1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0RB_0LE0LB_1RA1LB_---1RG_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_17 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RG_0LE0LA_1RF0LA_1RB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD0LG_0RE0RA_1LF0RA_1LB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD---_1RE0LG_1LA1RF_0LD0RB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD---_1LE0RG_1RA1LF_0RD0LB_0RF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_19 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LA0LD_1LD0LF_0LG---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_1RA0RD_1RD0RF_0RG---_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_20 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD---_1RE1LA_1LF0RA_1LG1LE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD---_1LE1RA_1RF0LA_1RG1RE_1RA1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LE_0LF1LA_1LA1LC_0LG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RE_0RF1RA_1RA1RC_0RG0LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0RA0LC_1LA1RG_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_0LA0RC_1RA1LG_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_0LE---_1LF1LE_1LA1RF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LB_0RE---_1RF1RE_1RA1LF_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2637_24 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0LA1LA_1RF0LA_0RD---_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0RA1RA_1LF0RA_0LD---_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
