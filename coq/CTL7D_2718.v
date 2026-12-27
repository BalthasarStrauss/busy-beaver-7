(* CTL7D_2718.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2718) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_00 : ~halts (TM_from_str "1RB1LA_1LB1LC_1RD0LG_0RF0RE_0RG0RC_1LB---_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1RC_1LD0RG_0LF0LE_0LG0LC_1RB---_0RA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_1RE0LF_0LC1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_1LE0RF_0RC1RG_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LB1RD_1RG1RE_1LF1RC_0LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RB1LD_1LG1LE_1RF1LC_0RD0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1RD_1LE1LD_1LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1LD_1RE1RD_1RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_04 : ~halts (TM_from_str "1RB1LA_1LC1LC_---0LD_1RE0LG_0LF1LA_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_---0RD_1LE0RG_0RF1RA_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_05 : ~halts (TM_from_str "1RB1LA_1LC1LC_1RA0LD_1RE0LE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_1LA0RD_1LE0RE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_06 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LF1RD_0RC0LE_---0RF_1LA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RF1LD_0LC0RE_---0LF_1RA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RA0LE_1RD0RF_0RG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LA0RE_1LD0LF_0LG---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_08 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LD_1RE0RC_1RF0RB_1LA0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RD_1LE0LC_1LF0LB_1RA0LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_09 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD0LD_1LE1LF_---0LC_0LG1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD0RD_1RE1RF_---0RC_0RG1LA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0LG_1LE1RD_0LB1LF_1LC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0RG_1RE1LD_0RB1RF_1RC1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_11 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0RC_0LE0LG_1RD0LA_---1RG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0LC_0RE0RG_1LD0RA_---1LG_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RC_0LE0LF_1LE0LA_0RC0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LC_0RE0RF_1RE0RA_0LC0LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_---0LE_1RF0LB_0RG0LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1LE_---0RE_1LF0RB_0LG0RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2718_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RB0LA_0LE0RF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LB0RA_0RE0LF_1LG0RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2718_15 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LE1LD_1LB0RE_1LA0LF_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_0RE1RD_1RB0LE_1RA0RF_1LG0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_16 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LE1LD_0RA1LF_0RB0LD_0LG0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1RE1RD_0LA1RF_0LB0RD_0RG0RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_17 : ~halts (TM_from_str "1RB1LB_0RC0LD_0LD0RA_1LE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0RD0LA_1RE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_18 : ~halts (TM_from_str "1RB1LB_1LC0RG_---1LD_1LE1RD_1LF0LF_1RB1LA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_---1RD_1RE1LD_1RF0RF_1LB1RA_0RD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_19 : ~halts (TM_from_str "1RB1LB_1LC1LB_0RE0LD_1LA0LC_0RA1RF_1RG0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RB_0LE0RD_1RA0RC_0LA1LF_1LG0LE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_20 : ~halts (TM_from_str "1RB1LB_1LC1LD_---1RB_1RF0LE_1LF0LB_1RG1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_---1LB_1LF0RE_1RF0RB_1LG1RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_21 : ~halts (TM_from_str "1RB1LB_1LC1LD_1RD0LB_1RB1RE_1LE0RF_1RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1LD0RB_1LB1LE_1RE0LF_1LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_22 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2718_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD1RE_0RB1RA_0RF---_1RG1LG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD1LE_0LB1LA_0LF---_1LG1RG_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2718_24 : ~halts (TM_from_str "1RB1LB_1RC0LD_1RD1RC_1LE0RF_1LA1LF_0LG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1LD1LC_1RE0LF_1RA1RF_0RG0LB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
