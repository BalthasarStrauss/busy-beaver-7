(* CTL7D_2487.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2487) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RC1LD_1LB1RE_0RA0RF_1LB1RG_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LC1RD_1RB1LE_0LA0LF_1RB1LG_1LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_01 : ~halts (TM_from_str "1RB---_0LC0RG_1RB1LD_1LE0LC_0LF1LE_1RA0LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LB1RD_1RE0RC_0RF1RE_1LA0RD_1LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_02 : ~halts (TM_from_str "1RB---_0LC1LB_0RE1LD_1RE0LG_1RF0RD_1RA1RE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0LE1RD_1LE0RG_1LF0LD_1LA1LE_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_03 : ~halts (TM_from_str "1RB---_0RC0LC_0RD1LE_0RE1RD_0LF0LA_1LG0LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD1RE_0LE1LD_0RF0RA_1RG0RG_1RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_1LE0LG_0RB0LA_1LG1RE_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_1RE0RG_0LB0RA_1RG1LE_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1LE0LE_1RB0LD_1RE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LG_1RE0RE_1LB0RD_1LE0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_06 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RG_1LE0LB_1LF1LD_1RD0LE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LG_1RE0RB_1RF1RD_1LD0RE_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_0LD0LE_1RF0LF_1RB0LA_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_0RD0RE_1LF0RF_1LB0RA_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_08 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LE_0RE0LC_0RA1RF_1LG1RB_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RE_0LE0RC_0LA1LF_1RG1LB_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_09 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RC_0LE0LB_0RG0LF_1LE0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LC_0RE0RB_0LG0RF_1RE0RG_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_10 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1LC_1LB0RA_0LE1LF_0LG0RC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1RC_1RB0LA_0RE1RF_0RG0LC_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LD_0LE0LG_0RA1LC_1RE1RF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RD_0RE0RG_0LA1RC_1LE1LF_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LF_0LE1LB_1LB0RC_1RG0LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RF_0RE1RB_1RB0LC_1LG0RC_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LC_0LE1LF_0RA1LB_1RG0LC_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RC_0RE1RF_0LA1RB_1LG0RC_0LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LB1RD_1LE0LE_1LA1LF_0LE0LG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RB1LD_1RE0RE_1RA1RF_0RE0RG_1LB0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_15 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0LF0LB_0RA0LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0LE_0RF0RB_0LA0RC_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_16 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1LC_0RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD1RC_0LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_17 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RD_1RF0RC_1LG0LF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LD_1LF0LC_1RG0RF_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_18 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LD0LE_1LF0LB_1RA0LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RD0RE_1RF0RB_1LA0RF_1LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_19 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1LC_0LE0LD_0RF0LC_1RF0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD1RC_0RE0RD_0LF0RC_1LF0LG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_20 : ~halts (TM_from_str "1RB---_1LB1RC_1RG0RD_1LD0LE_0RA0LF_1LG1LF_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LG0LD_1RD0RE_0LA0RF_1RG1RF_0LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2487_21 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1RD_0RG1RE_1LB0RC_1RA1LE_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF1LD_0LG1LE_1RB0LC_1LA1RE_1RE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_22 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1LB_1RE0LG_1RC0RB_0RA0RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD1RB_1LE0RG_1LC0LB_0LA0LD_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_23 : ~halts (TM_from_str "1RB---_1LC0RA_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2487_24 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC1RE_1RC0LF_0LD1LG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC1LE_1LC0RF_0RD1RG_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
