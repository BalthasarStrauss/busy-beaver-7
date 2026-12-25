(* CTL7D_861.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 861) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1RC_1LE0LF_1LF1RD_1LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1LC_1RE0RF_1RF1LD_1RA1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_861_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_1LE0RB_0LF0LG_1RC---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_1RE0LB_0RF0RG_1LC---_1LG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1LE1LE_1LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1RE1RE_1RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1LE1RB_1LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1RE1LB_1RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1LE1RD_0LB0LF_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1RE1LD_0RB0RF_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1RC1LE_1LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1LC1RE_1RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA0LD_1RE1LF_0RD1LB_1LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA0RD_1LE1RF_0LD1RB_1RD1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LC0LE_0RG0LF_---0LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RC0RE_0LG0RF_---0RG_0RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LC0LE_1LA0LF_---0LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RC0RE_1RA0RF_---0RG_0RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LC0LE_1LG0LF_---1LC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RC0RE_1RG0RF_---1RC_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1RD_1LE1LD_1LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1LD_1RE1RD_1RB0RF_1RC0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE0LF_1RA1LG_0LC0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_0RE0RF_1LA1RG_0RC0LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LF_1RA1LG_1RC0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_0RE1RF_1LA1RG_1LC0LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LD_0RB0LE_0RB0LF_1RA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RD_0LB0RE_0LB0RF_1LA0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LD_0RB0LE_0RB0LF_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RD_0LB0RE_0LB0RF_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LE_1LA0LF_---0LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RE_1RA0RF_---0RG_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LE_1LF0LG_1RA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RE_1RF0RG_1LA0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LA1RB_0RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RA1LB_0LD0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LF0RF_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RF0LF_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0RG_1LF0LG_1LA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0LG_1RF0RG_1RA1RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA0LE_1LA0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA0RE_1RA0RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA0LE_1LA0LF_---1LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA0RE_1RA0RF_---1RG_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA0LE_1LG0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA0RE_1RG0RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_861_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RB0LE_0LG0LF_0LC1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LB0RE_0RG0RF_0RC1RD_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
