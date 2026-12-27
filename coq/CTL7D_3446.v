(* CTL7D_3446.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3446) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3446_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD0LB_1RE---_1RF0RA_1LG0RE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD0RB_1LE---_1LF0LA_1RG0LE_0RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RE_1RA0LE_1LC0RF_1LC0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LE_1LA0RE_1RC0LF_1RC0LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RD_1RE1LD_0RA0LF_0LC1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LD_1LE1RD_0LA0RF_0RC1RB_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LA_1LE0RF_1RB0LF_1LE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RA_1RE0LF_1LB0RF_1RE0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0LF_1LE1RD_1RB0LF_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0RF_1RE1LD_1LB0RF_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD---_1LE0LB_1LF0RE_1LG0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD---_1RE0RB_1RF0LE_1RG0RD_1LA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB---_1RA1LE_1RF0LB_0LE0LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB---_1LA1RE_1LF0RB_0RE0RF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_07 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD1RA_1LE0LA_1LF0LE_0LB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1LD1LA_1RE0RA_1RF0RE_0RB0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_08 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LF1RD_0RC0LE_---1RC_1RA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RF1LD_0LC0RE_---1LC_1LA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_09 : ~halts (TM_from_str "1RB1LA_0LC1LE_1LA0LD_1LA0RF_---0LF_1RG0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RE_1RA0RD_1RA0LF_---0RF_1LG0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3446_10 : ~halts (TM_from_str "1RB1LA_0LC1LF_---1RD_1RE0RF_1LF0RG_1RD0LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RF_---1LD_1LE0LF_1RF0LG_1LD0RA_0LB1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_11 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_0LA---_0LA1LF_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_0RA---_0RA1RF_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_12 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE0LG_1RD1LF_0LA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE0RG_1LD1RF_0RA0RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_13 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RD_1RE0LF_1RG1RC_0LA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LD_1LE0RF_1LG1LC_0RA1RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_14 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD1RA_1LE1RD_0LA1LF_0LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD1LA_1RE1LD_0RA1RF_0RD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_15 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RG_0LA1LE_1RB0LF_---0LC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LG_0RA1RE_1LB0RF_---0RC_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_16 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0RA_0RE1LF_0LF---_1LG0RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0LA_0LE1RF_0RF---_1RG0LG_1LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LF1RA_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RF1LA_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RD0LE_1LA0LF_0LG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LD0RE_1RA0RF_0RG1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RB0RE_---1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LB0LE_---1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_1RC0LD_1LG1RF_0RC1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_1LC0RD_1RG1LF_0LC1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_21 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_22 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1LE0LF_0RA0LD_1LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1RE0RF_0LA0RD_1RA0RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_23 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF0LD_1LA0LG_0RF1LA_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RF0RD_1RA0RG_0LF1RA_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3446_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LF1LD_1LE---_1LC0LG_0RA0LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RF1RD_1RE---_1RC0RG_0LA0RD_1RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
