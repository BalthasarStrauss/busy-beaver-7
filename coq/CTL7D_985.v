(* CTL7D_985.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 985) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LB_0RD0LE_1LA---_1RG0LB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RB_0LD0RE_1RA---_1LG0RB_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LB_0RE1LG_1RB1LA_0LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RB_0LE1RG_1LB1RA_0RA0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LB_0RE1LG_1RB1LA_0LE0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RB_0LE1RG_1LB1RA_0RE0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LF0LD_1LE---_1LA0LG_1RB0RG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RF0RD_1RE---_1RA0RG_1LB0LG_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG1LD_1LE0LA_1LA1RE_---1RB_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG1RD_1RE0RA_1RA1LE_---1LB_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG1LD_1LE0LA_1LA1RE_0RE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG1RD_1RE0RA_1RA1LE_0LE1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG1LD_1LE0LA_1LA1RE_0RE1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG1RD_1RE0RA_1RA1LE_0LE1LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG1LD_1LE0LA_1LA1RE_0RE1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG1RD_1RE0RA_1RA1LE_0LE1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RA1LD_1RD1LE_1LA0LC_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1LA1RD_1LD1RE_1RA0RC_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_09 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE0LD_1LC0LC_1RF0RA_1RF1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE0RD_1RC0RC_1LF0LA_1LF1LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_985_10 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE1RD_0RE1LA_1RF0LC_1RB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE1LD_0LE1RA_1LF0RC_1LB1LG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_11 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LF1LD_1LE1LA_1RF0LC_1RA1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0RF1RD_1RE1RA_1LF0RC_1LA1LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LG0LD_1RD1RE_0LF0RA_---1LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1RG0RD_1LD1LE_0RF0LA_---1RE_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_13 : ~halts (TM_from_str "1RB1LC_1LC1LA_1LG0LD_1LE0LA_1RF1LE_1LB0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RA_1RG0RD_1RE0RA_1LF1RE_1RB0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_14 : ~halts (TM_from_str "1RB1LC_1LC1LA_1RE0LD_1LE0LG_1RF1LE_1LB0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RA_1LE0RD_1RE0RG_1LF1RE_1RB0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_15 : ~halts (TM_from_str "1RB1LC_1LC1LB_---0LD_0LE1LD_1RF0RG_1RE1RA_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_---0RD_0RE1RD_1LF0LG_1LE1LA_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_16 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LE0LD_1LA0RA_1RE0RF_1LD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RE0RD_1RA0LA_1LE0LF_1RD0LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_17 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LG0LD_1LE0LA_1RF1LE_1LB0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RG0RD_1RE0RA_1LF1RE_1RB0LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_985_18 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RD0LC_1LE1RF_1LA0RB_---1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0LD0RC_1RE1LF_1RA0LB_---1LG_0LE0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_19 : ~halts (TM_from_str "1RB1LC_1LC1LB_1LD0LB_0RE0LA_1RG0RF_1RB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_1RD0RB_0LE0RA_1LG0LF_1LB1LD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_20 : ~halts (TM_from_str "1RB1LC_1LC1LB_1LD1LA_1RE0LB_---0RF_0LB0RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_1RD1RA_1LE0RB_---0LF_0RB0LG_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_21 : ~halts (TM_from_str "1RB1LC_1LC1LE_1LA0LD_1LA1LA_0RG1RF_---1RE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_1RA0RD_1RA1RA_0LG1LF_---1LE_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_22 : ~halts (TM_from_str "1RB1LC_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RG_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_985_23 : ~halts (TM_from_str "1RB1LC_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_985_24 : ~halts (TM_from_str "1RB1LC_1LC1LG_1LA0LD_1LE0RF_1LF0LB_1RD1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1RA0RD_1RE0LF_1RF0RB_1LD1LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
