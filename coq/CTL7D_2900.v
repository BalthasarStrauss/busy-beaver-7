(* CTL7D_2900.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2900) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_0LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_---0LD_1RE1LG_0RF0LB_1LG1RE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_---0RD_1LE1RG_0LF0RB_1RG1LE_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LD_1RA1RE_1RG0LD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---0RD_1RA1RD_1LA1LE_1LG0RD_0RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA0LC_1LA0RG_1RA0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA0RC_1RA0LG_1LA0LC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RG_1LE0RF_1LF0LE_0LA1LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LG_1RE0LF_1RF0RE_0RA1RG_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_05 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RG_1LE1RB_1LF0LE_0LA1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LG_1RE1LB_1RF0RE_0RA1RF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_06 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RB_0RA1LE_1RD1LF_0LE1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LB_0LA1RE_1LD1RF_0RE1LG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_07 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0LC_1RB0LC_1RA0RG_1RB---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0RC_1LB0RC_1LA0LG_1LB---_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_1RB1LE_0LD1LF_1LB0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LA_1LB1RE_0RD1RF_1RB0RD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RF_1LE0LD_1LF0LE_1RA1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LF_1RE0RD_1RF0RE_1LA1RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_10 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD1RG_1RE1LD_0RA0LB_0LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD1LG_1LE1RD_0LA0RB_0RD0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_11 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1LA_1LA0RE_1LC---_1RG0LE_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1RA_1RA0LE_1RC---_1LG0RE_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0RE_1LE1LF_1LA0LD_1RA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD0LE_1RE1RF_1RA0RD_1LA1RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RF_1LE0LD_1LF0LE_1RA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LF_1RE0RD_1RF0RE_1LA1RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RA_1LE1LE_1LF0LD_1RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD1LA_1RE1RE_1RF0RD_1LA0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_15 : ~halts (TM_from_str "1RB0RG_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1RB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1LB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_16 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RE0LD_1LC0RF_1RA1RF_1LF1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LE0RD_1RC0LF_1LA1LF_1RF1RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_17 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF1LD_1RD1LE_1LE1LB_1LC1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF1RD_1LD1RE_1RE1RB_1RC1LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_18 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RA0LD_1RE1LB_1RA0RD_1LD1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LA0RD_1LE1RB_1LA0LD_1RD1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_19 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RE1RD_1LE---_1LF0LF_1RA0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LE1LD_1RE---_1RF0RF_1LA0RE_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2900_21 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RE_0LE0LD_1RA0RF_0LC---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LE_0RE0RD_1LA0LF_0RC---_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_22 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD1LC_1RE1LF_1LB0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1LD1RC_1LE1RF_1RB0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_23 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LB1LA_0LE1LD_1RF0LF_1RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RB1RA_0RE1RD_1LF0RF_1LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2900_24 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD1LE_1RE1LD_1LF0RF_1RA1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD1RE_1LE1RD_1RF0LF_1LA1RC_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
