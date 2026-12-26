(* CTL7D_1127.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1127) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RE_1RC0LF_1RB0LE_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RA0LE_1LC0RF_1LB0RE_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_01 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1RE1LD_0LD0LF_1LC0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1LE1RD_0RD0RF_1RC0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_02 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RC_1RE0RF_0LF0RA_1LG0LA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LC_1LE0LF_0RF0LA_1RG0RA_0RD0RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_03 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RC_1RE0RF_0LF0RA_1LG0LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LC_1LE0LF_0RF0LA_1RG0RA_0RD1LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RC_1RE0RF_0LF0RA_1LG0LA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LC_1LE0LF_0RF0LA_1RG0RA_0RD1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_05 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0LB_1RE1RG_1LF0LF_0LB0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0RB_1LE1LG_1RF0RF_0RB0LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1RE1RG_1LF0LF_0LB0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LF_1LE1LG_1RF0RF_0RB0LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_07 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RG_1LA1LD_1RF0LD_---0RA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LG_1RA1RD_1LF0RD_---0LA_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_08 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1LD_1LE0RG_1LF0LF_0LB0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD1RD_1RE0LG_1RF0RF_0RB0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_09 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RG_1LE1RF_0LA0LB_0RG---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD1LG_1RE1LF_0RA0RB_0LG---_0LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1127_10 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0LD_0LG0RE_0RB1LF_1LC---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0RD_0RG0LE_0LB1RF_1RC---_1RB0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_11 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RA_1LG1LA_1LF0LD_0RB1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LA_1RG1RA_1RF0RD_0LB1LF_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RF_0RA0LA_0LA0LD_0RG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LF_0LA0RA_0RA0RD_0LG---_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1127_13 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RF_1LB0RE_1LD1LA_1RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LF_1RB0LE_1RD1RA_1LG1LC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_14 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD---_1LA0RG_0LB0RF_1RB0LD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD---_1RA0LG_0RB0LF_1LB0RD_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_15 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RG_1LA1LD_1RF0LD_0LF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LG_1RA1RD_1LF0RD_0RF0LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_16 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LC_0LE1RF_0LA1LA_0RG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1RC_0RE1LF_0RA1RA_0LG0LD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_17 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LC_0LE1RF_0LA1LA_0RG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1RC_0RE1LF_0RA1RA_0LG0LD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_18 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RB_1LB0RE_1RG1LF_0LC1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1LB_1RB0LE_1LG1RF_0RC1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_19 : ~halts (TM_from_str "1RB1LE_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_20 : ~halts (TM_from_str "1RB1LE_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_21 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0RD_0RF0LA_1LA1RF_---0RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0LD_0LF0RA_1RA1LF_---0LG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_22 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0RD_0RF0LA_1LA1RF_---0RG_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0LD_0LF0RA_1RA1LF_---0LG_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_23 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0RF_---0LA_0LB0LD_1RG1RF_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0LF_---0RA_0RB0RD_1LG1LF_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1127_24 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0RF_0RA0LA_0LA0LD_0RG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0LF_0LA0RA_0RA0RD_0LG---_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
