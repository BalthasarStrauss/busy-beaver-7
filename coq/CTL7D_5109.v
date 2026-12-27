(* CTL7D_5109.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5109) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RB0LE_---1LF_0LA0LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LB0RE_---1RF_0RA0RG_1LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RE_0LA0LE_0LG0RF_0LC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LE_0RA0RE_0RG0LF_0RC---_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RE_0LA1RE_1RB1LF_---0LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LE_0RA1LE_1LB1RF_---0RG_1LD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_03 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_0RG1LD_1RB---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_0LG1RD_1LB---_1RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_04 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA0LE_1RD1LF_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA0RE_1LD1RF_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA1LE_1RA0RF_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA1RE_1LA0LF_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_06 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0RF0LE_0LA0RF_0LC1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0LF0RE_0RA0LF_0RC1RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_07 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1RF0LE_1RF1LD_1RF1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1LF0RE_1LF1RD_1LF1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_08 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0LA0LE_0LA1LD_0LG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0RA0RE_0RA1RD_0RG---_0RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0LE_0LA0RF_0LC---_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0RE_0RA0LF_0RC---_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA1LE_1RA0RF_---0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA1RE_1LA0LF_---0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA1LE_1RA0RF_1RB0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA1RE_1LA0LF_1LB0RC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LE1LE_1RA0RF_1LE0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RE1RE_1LA0LF_1RE0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1LA0LE_0LA0LF_1RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1RA0RE_0RA0RF_1LD0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_14 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1LE0LE_0LA0LF_0RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1RE0RE_0RA0RF_0LD0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_15 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RA_0LF0LE_0LA1LD_0LG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LA_0RF0RE_0RA1RD_0RG1RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_16 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RF_0LF0LE_0LA1LD_0LG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LF_0RF0RE_0RA1RD_0RG1RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_17 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RF_0RB1LE_1RA0LD_0LG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LF_0LB1RE_1LA0RD_0RG0LD_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5109_18 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0RE_0LE1LD_1RF1RG_0LG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0LE_0RE1RD_1LF1LG_0RG---_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_19 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RG_0LA0LE_0LA0RF_0LC1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LG_0RA0RE_0RA0LF_0RC1LC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_20 : ~halts (TM_from_str "1RB0LB_0LC0RC_0RF1RD_1LE0LD_1LC1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_0LF1LD_1RE0RD_1RC1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_21 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1LC_1LA0LG_0RA1RF_1LE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD1RC_1RA0RG_0LA1LF_1RE0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_22 : ~halts (TM_from_str "1RB0LB_0LC1LA_0RA1RD_1RE1RG_1RF0RC_1LB1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_0LA1LD_1LE1LG_1LF0LC_1RB1LC_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_23 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LE1LE_1LF1LE_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RE1RE_1RF1RE_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5109_24 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LE1LE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RE1RE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
