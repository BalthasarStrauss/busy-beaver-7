(* CTL7D_5745.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5745) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB0LD_0LE0LF_0RC1LD_1LB0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB0RD_0RE0RF_0LC1RD_1RB0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_0LE1LG_1LF0LC_1LA---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_0RE1RG_1RF0RC_1RA---_1LG0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LD_1LE1LE_0RB0LB_1RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RD_1RE1RE_0LB0RB_1LG1LA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_04 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RD0LC_1RE1RD_1RA0RF_1RD0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_0LD0RC_1LE1LD_1LA0LF_1LD0LG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_05 : ~halts (TM_from_str "1RB1LA_1LC1RC_1RA1RD_0RB1LE_---0LF_1RG0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LC_1LA1LD_0LB1RE_---0RF_1LG0RG_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5745_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RG_0RE1LD_0RA0LF_0LD0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LG_0LE1RD_0LA0RF_0RD0RB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5745_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_0RB1RE_1RG1LF_0LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LB_0LB1LE_1LG1RF_0RA0RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_08 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE1RD_1RC1RF_0RD0LA_0LB---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE1LD_1LC1LF_0LD0RA_0RB---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_09 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD0RF_1LD1LE_0LE1RA_---0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1LD0LF_1RD1RE_0RE1LA_---0LG_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_10 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD0RF_1LD1LE_0LE1RA_---0RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1LD0LF_1RD1RE_0RE1LA_---0LG_0LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_11 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RB_1LB1RC_0LF---_1LF1LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1LD0LB_1RB1LC_0RF---_1RF1RG_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_12 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LD0LD_0RE0LC_1RF0RA_---1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_1RD0RD_0LE0RC_1LF0LA_---1RB_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_13 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LG0LF_1LE0LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RG0RF_1RE0RE_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LF_1LE1RB_1LF0LD_0RG1LE_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RF_1RE1LB_1RF0RD_0LG1RE_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_15 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LC_0RB0RG_1RD1RF_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RC_0LB0LG_1LD1LF_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_16 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RF_1LE0RG_0LD0LA_0RB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LF_1RE0LG_0RD0RA_0LB0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_17 : ~halts (TM_from_str "1RB1LC_1LA1LA_1LD0RG_0RE0LC_---1RF_1LC1RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_1RD0LG_0LE0RC_---1LF_1RC1LE_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_18 : ~halts (TM_from_str "1RB1LC_1LB0LC_1LD0LA_1LE1LG_1RF0RE_0LC1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1RD0RA_1RE1RG_1LF0LE_0RC1LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_19 : ~halts (TM_from_str "1RB1LC_1LC1RA_---1RD_0RB1RE_1LF0LF_0RG1LE_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LA_---1LD_0LB1LE_1RF0RF_0LG1RE_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_20 : ~halts (TM_from_str "1RB1LC_1RC0LA_0RD0RC_1LE1LF_0LE1RA_1LG---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_0LD0LC_1RE1RF_0RE1LA_1RG---_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_21 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LA0LD_1LE1LD_0RF1RG_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RA0RD_1RE1RD_0LF1LG_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_22 : ~halts (TM_from_str "1RB1LD_0LB1RC_1RD---_0RE0RF_1LB0RG_1LF0RA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1LD---_0LE0LF_1RB0LG_1RF0LA_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_23 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LG1LA_1RE0LB_---1RF_0RA0RF_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RG1RA_1LE0RB_---1LF_0LA0LF_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5745_24 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RB_0LA0LB_0RF1LE_---1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LB_0RA0RB_0LF1RE_---1LG_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
