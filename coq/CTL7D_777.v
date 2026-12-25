(* CTL7D_777.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 777) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_777_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LC_0LF0LD_0LB1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RC_0RF0RD_0RB1LG_1LA0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_01 : ~halts (TM_from_str "1RB---_1LC0RC_1LF1RD_1RA1LE_1RG0LF_0LE1LC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RF1LD_1LA1RE_1LG0RF_0RE1RC_0LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LC0LG_1LF1RF_0RG0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RC0RG_1RF1LF_0LG0RF_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_03 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LD_1LC1RF_0RF0RD_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RD_1RC1LF_0LF0LD_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LC_0LE0LF_1LA1RF_1RG0RF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RC_0RE0RF_1RA1LF_1LG0LF_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RF1LD_0RD0LE_1RC0LG_0RA0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LF1RD_0LD0RE_1LC0RG_0LA0RG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC1LB_1RF0RD_0RA0RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC1RB_1LF0LD_0LA0LG_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1LF1RC_0LG1RC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1RF1LC_0RG1LC_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0RF_1LF1RC_0LG1LA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0LF_1RF1LC_0RG1RA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LA0RD_1LE1LD_1RB0LG_0RB1LE_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RA0LD_1RE1RD_1LB0RG_0LB1RE_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RG1LA_0LG1RB_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LG1RA_0RG1LB_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_0RE0LG_0LF0RA_1RC1LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_0LE0RG_0RF0LA_1LC1RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_12 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_0LF0RE_1RB1RE_1LB0LG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RA0RB_0RF0LE_1LB1LE_1RB0RG_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_13 : ~halts (TM_from_str "1RB---_1LC1RA_1RF0LD_1RE0LD_0RF1LG_0LB1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LF0RD_1LE0RD_0LF1RG_0RB1LG_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_14 : ~halts (TM_from_str "1RB---_1LC1RB_0RE1LD_1RE0LG_1LF0RC_0LA---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LE1RD_1LE0RG_1RF0LC_0RA---_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_15 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1RC_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1LC_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_16 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB0RB_1RA1LF_0LG0LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB0LB_1LA1RF_0RG0RF_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_17 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE1LD_1RB0RF_1RA0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE1RD_1LB0LF_1LA0LG_1LE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_18 : ~halts (TM_from_str "1RB---_1LC1RF_1LF1LD_0LE0LC_0LB1LF_1RB0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RF1RD_0RE0RC_0RB1RF_1LB0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_777_19 : ~halts (TM_from_str "1RB---_1LC1RF_1RF1LD_0LE1LB_1LA0LF_1RG0RC_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LF1RD_0RE1RB_1RA0RF_1LG0LC_1RC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_20 : ~halts (TM_from_str "1RB---_1LC1RG_0RA1LD_1LE0LE_0LF1LD_0RA0LC_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LA1RD_1RE0RE_0RF1RD_0LA0RC_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_21 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0RD0LE_0LF1LB_1RF0RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0LD0RE_0RF1RB_1LF0LB_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_22 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_0LF0LE_0LB0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_0RF0RE_0RB0RF_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_23 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RB_1LE1RA_1LF0LE_0LA1LG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LB_1RE1LA_1RF0RE_0RA1RG_0RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_777_24 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1RG1RF_1RF1RC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1LG1LF_1LF1LC_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
