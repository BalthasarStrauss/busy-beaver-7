(* CTL7D_2553.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2553) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_00 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LC_1RE0RB_1RD0RF_1RA0LA_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD0RC_1LE0LB_1LD0LF_1LA0RA_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_01 : ~halts (TM_from_str "1RB---_1LC0RB_0RG1LD_0LE1LD_0LF0LD_1LA0LC_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LG1RD_0RE1RD_0RF0RD_1RA0RC_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_02 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0LC_1LE1RA_0LF0LE_1RG1RA_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0RC_1RE1LA_0RF0RE_1LG1LA_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_03 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LB_1RE0LC_0RD1RF_1LF0RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RB_1LE0RC_0LD1LF_1RF0LG_0LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_04 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0RF_1RF0LC_1RG0RE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0LF_1LF0RC_1LG0LE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_05 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LB_0RE0LC_1LA1RF_0LD0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RB_0LE0RC_1RA1LF_0RD0LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2553_06 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LC_1RE0LE_0RB0LF_1LG1LA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RC_1LE0RE_0LB0RF_1RG1RA_0LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RA0LG_1LC1RG_0RG0RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF0RD_1LA0RG_1RC1LG_0LG0LE_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RG0LD_1LE0LA_0LF0RF_1LC0RA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG0RD_1RE0RA_0RF0LF_1RC0LA_0RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2553_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RC1LA_0LG0RG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LC1RA_0RG0LG_1RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_0LE1RA_1RG1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_0RE1LA_1LG1LG_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LC_0LE0LD_0RF0LC_1RF1LG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RC_0RE0RD_0LF0RC_1LF1RG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_12 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_13 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1RE0LC_1LF1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1LE0RC_1RF1RB_0LG0RB_0LA1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_14 : ~halts (TM_from_str "1RB---_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_15 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1LC_1RE0LB_0RF0RE_1LB0RD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RD1RC_1LE0RB_0LF0LE_1RB0LD_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2553_16 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1RD_1RC1LE_1LF0RC_0LA0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RE1LD_1LC1RE_1RF0LC_0RA0RG_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_17 : ~halts (TM_from_str "1RB---_1LC1RB_0RE0RD_0RC0LB_1LE1LF_0LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LE0LD_0LC0RB_1RE1RF_0RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_18 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0LB_1RE0LC_0LF0RF_1RG0RA_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0RB_1LE0RC_0RF0LF_1LG0LA_0RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_19 : ~halts (TM_from_str "1RB---_1LC1RC_1RG0LD_0RE0LE_0LF1LB_1RF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LG0RD_0LE0RE_0RF1RB_1LF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_20 : ~halts (TM_from_str "1RB---_1LC1RF_0LA1RD_0RE1LE_1LF1RC_1LG0RF_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RA1LD_0LE1RE_1RF1LC_1RG0LF_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_21 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0LE0LC_0RA1RB_1RB0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0RE0RC_0LA1LB_1LB0LG_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_22 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LC0RG_1LF1LC_0RB1RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RC0LG_1RF1RC_0LB1LD_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_23 : ~halts (TM_from_str "1RB---_1LC1RF_1RA0LD_1LE1RG_0LC0LB_1RD0LB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LA0RD_1RE1LG_0RC0RB_1LD0RB_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2553_24 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
