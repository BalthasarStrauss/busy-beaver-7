(* CTL7D_3755.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3755) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0LC_1RE1LA_0LA0RF_1RB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0RC_1LE1RA_0RA0LF_1LB1LG_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0RB0LB_0LF---_0RA1LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LG_0LB0RB_0RF---_0LA1RD_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3755_02 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RB_1RE1RD_0RF0RA_1LG---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RD0LB_1LE1LD_0LF0LA_1RG---_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3755_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RB_1RE---_1RF0RA_1LF1LB_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LB_1LE---_1LF0LA_1RF1RB_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RB_1RE1LB_1RF0RA_1LB---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LB_1LE1RB_1LF0LA_1RB---_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3755_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LA0LB_1RF0RA_---0RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RA0RB_1LF0LA_---0LG_1RD1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RF_1LF1LA_0LA0RA_1RG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LF_1RF1RA_0RA0LA_1LG0RA_---1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LA0LA_---1RB_1RF1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LF_1RA0RA_---1LB_1LF1LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1RE_1LE0LA_1LA1RA_0RG1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1LE_1RE0RA_1RA1LA_0LG1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_1LA1LE_1LF0LA_1RB0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_1RA1RE_1RF0RA_1LB0RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RC_1LE0LC_0RE0LF_1LA---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0LC_1RE0RC_0LE0RF_1RA---_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RA_1LA1LE_0LF1RF_---0LA_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LA_1RA1RE_0RF1LF_---0RA_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA1RF_---0LE_1LF0LA_0RG1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RA1LF_---0RE_1RF0RA_0LG1LG_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_13 : ~halts (TM_from_str "1RB1LD_1RC1RA_1RD0RA_0LE0LF_1RD1LE_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1LD0LA_0RE0RF_1LD1RE_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LD_0LE0LC_1RF1LE_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RD_0RE0RC_1LF1RE_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_15 : ~halts (TM_from_str "1RB1LD_1RC1RD_0RD---_0RE1RG_1LE0LF_1LE0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_0LD---_0LE1LG_1RE0RF_1RE0RA_1LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_16 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_1RB0LE_1LC0LG_1LA0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_1LB0RE_1RC0RG_1RA0LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_17 : ~halts (TM_from_str "1RB1LE_0LB0LC_1RD0RC_0LA0RB_1RF0LC_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0RC_1LD0LC_0RA0LB_1LF0RC_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_18 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RC0RD_1RE1RF_1LA1LG_1LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LC0LD_1LE1LF_1RA1RG_1RB0LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_19 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RC1LD_1RE1RG_1LA1LF_---0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LC1RD_1LE1LG_1RA1RF_---0LG_1RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_20 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1LC_1RF1RA_1RF0LA_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1LD1RC_1LF1LA_1LF0RA_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_21 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD0LB_1RA1LD_---0LF_1RG0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD0RB_1LA1RD_---0RF_1LG0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_22 : ~halts (TM_from_str "1RB1LE_0LC1LD_---1LA_1RB1RD_1RG0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_---1RA_1LB1LD_1LG0RF_1RE1RG_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_23 : ~halts (TM_from_str "1RB1LE_0LC1RD_---1LA_1RB0RG_1LC0LF_1LG0LA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_---1RA_1LB0LG_1RC0RF_1RG0RA_1LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3755_24 : ~halts (TM_from_str "1RB1LE_0LC1RG_1RD1LC_---1RA_0RB0LF_1RE1LE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_1LD1RC_---1LA_0LB0RF_1LE1RE_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
