(* CTL7D_3078.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3078) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_00 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RD1RC_1LE0LF_1LF0RG_1RA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_0LD1LC_1RE0RF_1RF0LG_1LA0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_01 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB1LD_0LE0RF_1LC0LG_1RA1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_1LB1RD_0RE0LF_1RC0RG_1LA1RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_02 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD0LB_0RF0RE_1RD1RG_1LB---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD0RB_0LF0LE_1LD1LG_1RB---_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_03 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_0LG1LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_0RG1RB_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_1RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3078_05 : ~halts (TM_from_str "1RB0RC_1LC0RB_0RD0LC_1LE1RA_0LF---_1LC1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0LD0RC_1RE1LA_0RF---_1RC1RG_1RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_06 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LG_1LF0LB_0LC1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RG_1RF0RB_0RC1RD_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_07 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LE0LD_1RE1LB_0LF1LG_---1LA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_0RE0RD_1LE1RB_0RF1RG_---1RA_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_08 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LD1RA_1LE1RG_1LF1LD_0LA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1RD1LA_1RE1LG_1RF1RD_0RA0RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0RE0LE_1LD0LB_1RG---_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_0LE0RE_1RD0RB_1LG---_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE0LG_---0LF_1RG1LC_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA1RD_1LE0RG_---0RF_1LG1RC_1RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LF1RD_---1LE_0LB0RD_1RA0RF_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_0RF1LD_---1RE_0RB0LD_1LA0LF_1RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_12 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0LB_1LF0LE_1LF---_1RG1LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0LD0RB_1RF0RE_1RF---_1LG1RC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_13 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0RD_0RF0LE_1LB0LG_1RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA0LD_0LF0RE_1RB0RG_1LG1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD0LB_0LF1RE_0RD1RG_1RA---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD0RB_0RF1LE_0LD1LG_1LA---_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_15 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD0LB_1RE0LD_1RF1LA_1RD0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD0RB_1LE0RD_1LF1RA_1LD0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_16 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_0RF0LB_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_0LF0RB_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_17 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RF1LD_1RB0LE_0LD1LB_1RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LF1RD_1LB0RE_0RD1RB_1LG0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_18 : ~halts (TM_from_str "1RB0RC_1LC1RE_---1LD_1LA0LE_1RF0LC_1RG1RB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_---1RD_1RA0RE_1LF0RC_1LG1LB_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_19 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LD_0LE0LC_1RF1RB_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RD_0RE0RC_1LF1LB_0LA0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_20 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB0LD_0LB1LF_0RD---_0RF0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LB0RD_0RB1RF_0LD---_0LF0LG_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_21 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD1RA_1LE1LE_0LA0LD_0RG1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD1LA_1RE1RE_0RA0RD_0LG1LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3078_22 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0RF_0LE0LD_1LA1RB_0RC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD0LF_0RE0RD_1RA1LB_0LC1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_23 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD1RC_0RE0LF_1LF1RA_0LD0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_0LD1LC_0LE0RF_1RF1LA_0RD0RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3078_24 : ~halts (TM_from_str "1RB0RC_1RC1LA_1RD0LF_1RE0RG_1LF1RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RA_1LD0RF_1LE0LG_1RF1LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
