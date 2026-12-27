(* CTL7D_5149.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5149) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_00 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RB1LD_1RE1RA_1LE0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_1LB1RD_1LE1LA_1RE0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_0RE1RE_1LF1RB_0LG1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_0LE1LE_1RF1LB_0RG1LG_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_02 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA0LD_0RE1RD_0LB1LC_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA0RD_0LE1LD_0RB1RC_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_04 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RD_0RA1LB_1LC0LD_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD0LD_0LA1RB_1RC0RD_1RG0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_1RB---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_1LB---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_08 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RF_0LA0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LF_0RA0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_09 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1RG_1RE0RD_1LA1RE_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD1LG_1LE0LD_1RA1LE_0RA1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_10 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RF_1RA0LE_0LF0LB_0RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LF_1LA0RE_0RF0RB_0LD0LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_11 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RC_0LE1LD_1LB1LF_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LC_0RE1RD_1RB1RF_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_0RB0LE_1RF1RE_1LA1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LG_0LB0RE_1LF1LE_1RA1RC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RA_1LE0RC_0LF0LD_1RC1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LA_1RE0LC_0RF0RD_1LC1RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5149_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RA_1LE1RD_1LA0LD_0RB0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1LA_1RE1LD_1RA0RD_0LB0RC_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_15 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_1LE1RB_---0LF_0LA0LC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD1LC_1RE1LB_---0RF_0RA0RC_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_16 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD0LC_0RE0RC_1LF0RF_0LB---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1LD0RC_0LE0LC_1RF0LF_0RB---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RF1LD_0LE0LD_0RA1LA_0LA0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LF1RD_0RE0RD_0LA1RA_0RA0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_18 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA0LD_0RA1LE_1LF---_0LB1LC_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LA0RD_0LA1RE_1RF---_0RB1RC_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_19 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_1LE0RF_1LG1RB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_---1LE_1RE0LF_1RG1LB_1RC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA0RG_1LF0RC_1LB---_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA0RD_1LA0LG_1RF0LC_1RB---_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5149_21 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RE1LD_0RE0LD_1RB0LF_1LA---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0LE1RD_0LE0RD_1LB0RF_1RA---_0RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_22 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LC0LD_1LA1RE_1LB0RF_1RD0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RC0RD_1RA1LE_1RB0LF_1LD0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_23 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RA_1LE1LD_---1LF_0LA0LC_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LA_1RE1RD_---1RF_0RA0RC_1RB1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5149_24 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RF_0LA1LE_1RF0LC_1RB0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LF_0RA1RE_1LF0RC_1LB0RD_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
