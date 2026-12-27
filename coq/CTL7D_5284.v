(* CTL7D_5284.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5284) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_00 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LB0RG_1RB0RE_1RF0LF_1LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RB0LG_1LB0LE_1LF0RF_1RA1RF_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_01 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RD_1LG0RE_0LA1RF_1RG1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LD_1RG0LE_0RA1LF_1LG1LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_02 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RD_---1LA_1LF0RA_0RG0LB_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD0LD_---1RA_1RF0LA_0LG0RB_0RA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_03 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE0LD_0LB---_1LA0RE_0LG0LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE0RD_0RB---_1RA0LE_0RG0RF_0LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_04 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD---_1RE0RG_1LB1LA_0LG1RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_0LD---_1LE0LG_1RB1RA_0RG1LG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_1LA0LD_0RE1RB_1LG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RB_1RA0RD_0LE1LB_1RG---_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_06 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE0LD_1LB1LD_---1RF_1RA0RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE0RD_1RB1RD_---1LF_1LA0LG_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_07 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RD_0LE1LC_1RF0LF_0RG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0RD0LD_0RE1RC_1LF0RF_0LG0RD_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_08 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1RE---_1LF0LB_1LB0LE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LG_1LE---_1RF0RB_1RB0RE_0LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_09 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RB_0LE0RA_1LA---_0LG0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LB_0RE0LA_1RA---_0RG0RD_1RB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RA0LE_1RD1LD_---0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LA_1LA0RE_1LD1RD_---0RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0LG_0LA0RB_1LA0RB_0LA---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0RG_0RA0LB_1RA0LB_0RA---_1RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_1RE1RF_1LB0LC_1RA0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_1LE1LF_1RB0RC_1LA0LC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_1RE1LE_1RC1LC_0LB0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_1LE1RE_1LC1RC_0RB0RA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_14 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0LA_0LD0LF_1RC0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_0RE0RA_0RD0RF_1LC0LC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_15 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_1RE0LE_1LC0RA_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RF_1LE0RE_1RC0LA_1RA0RF_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_16 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD1RA_0RE0LG_1RF---_1LC0LC_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD1LA_0LE0RG_1LF---_1RC0RC_1RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RF0LD_1LE0RB_0LC0LA_1LA1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LF0RD_1RE0LB_0RC0RA_1RA1LD_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_18 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RE0LA_0RF0LA_0RB1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1LE0RA_0LF0RA_0LB1LF_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_19 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0LA0LE_0LF1LD_1RB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0LA_0RA0RE_0RF1RD_1LB0RF_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_20 : ~halts (TM_from_str "1RB1LG_1RC1LC_1RD1LD_0LB1RE_0RD0LF_0LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_1LD1RD_0RB1LE_0LD0RF_0RE0RA_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5284_21 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD---_1LE0LF_0RA0LD_1RD0LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD---_1RE0RF_0LA0RD_1LD0RG_1LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_22 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE1RB_---1RF_1RG0RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE1LB_---1LF_1LG0LA_0LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0RA0LE_0LF0LA_1RG1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_0LA0RE_0RF0RA_1LG1RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5284_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE0LD_0RB1LF_1RB0LG_1LA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RE0RD_0LB1RF_1LB0RG_1RA0RC_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
