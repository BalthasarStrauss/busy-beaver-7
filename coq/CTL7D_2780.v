(* CTL7D_2780.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2780) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LE0LE_1LA0LD_1RG---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RE0RE_1RA0RD_1LG---_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD---_1LE0LG_1LA1LF_1LD1RA_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD---_1RE0RG_1RA1RF_1RD1LA_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RF_1LA0LA_0LA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA0LF_1RA0RA_0RA1LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RF_1LA0LA_1LG0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA0LF_1RA0RA_1RG0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA1RG_1LA0LF_1LE1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA1LG_1RA0RF_1RE1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RF_---1LE_1LF0LF_1RA0LG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LF_---1RE_1RF0RF_1LA0RG_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LA_1LE1RD_1LF1LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1RA_1RE1LD_1RF1RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD---_1RF1LE_1LD0LB_0RA1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD---_1LF1RE_1RD0RB_0LA1LG_1LE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2780_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1RB_1RG1LA_0LF1LE_0LD0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1LB_1LG1RA_0RF1RE_0RD0RA_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LC_1LE---_1RB1LA_1LB0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RC_1RE---_1LB1RA_1RB0RG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RE_1LA0LA_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LE_1RA0RA_1LB0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LF_1RE---_1LF0LG_1LA1LF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RF_1LE---_1RF0RG_1RA1RF_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_12 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD---_1RG0RE_1RF0LF_1RD0LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD---_1LG0LE_1LF0RF_1LD0RG_1RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_1LF1LD_0RG0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_1RF1RD_0LG0RG_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LC_---1LA_1LA1LC_1LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RC_---1RA_1RA1RC_1RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2780_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RF_0RF0LA_1RF1LA_1RD1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LF_0LF0RA_1LF1RA_1LD1RG_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2780_16 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD---_0RE1RG_1LE1RA_1RD0LA_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD---_0LE1LG_1RE1LA_1LD0RA_0LF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_17 : ~halts (TM_from_str "1RB0LF_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_18 : ~halts (TM_from_str "1RB0LF_0LC0RD_---0LD_1RE1LA_1RF1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---0RD_1LE1RA_1LF1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_19 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LA1RD_0RE0RB_1LE0RC_0LA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RA1LD_0LE0LB_1RE0LC_0RA1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_20 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LB1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_0RB1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_21 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LA0LD_1RF1RE_1RC1RG_0RD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RA0RD_1LF1LE_1LC1LG_0LD0RB_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2780_22 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RF_1RE---_1RF0LA_1LA0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LF_1LE---_1LF0RA_1RA0RG_0RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_23 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC0LD_1LA0LE_0RA1LG_1LD1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC0RD_1RA0RE_0LA1RG_1RD1RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2780_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1LA_1LE1LC_0RA0LC_1LB---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1RA_1RE1RC_0LA0RC_1RB---_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
