(* CTL7D_6826.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6826) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_00 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0RD_0LE0RG_1RF0RC_1LD0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RF0LD_0RE0LG_1LF0LC_1RD0RB_0LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RD0LB_1LB0LA_1RF0LD_0RG1LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LD0RB_1RB0RA_1LF0RD_0LG1RB_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_02 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RG_0LF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LA1LD_0LB1RF_0RE0RF_1LG0LC_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RA1RD_0RB1LF_0LE0LF_1RG0RC_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RD_0RE0LF_1LC0LG_0LE0LG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RD1LD_0LE0RF_1RC0RG_0RE0RG_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_05 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_06 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RD_1RE0LF_0RF1RA_1LC0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LD_1LE0RF_0LF1LA_1RC0RG_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_1RE1LB_1LC1RD_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_1LE1RB_1RC1LD_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0LD1LE_0LF0LE_1LA1LF_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_0RD1RE_0RF0RE_1RA1RF_1LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6826_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0LD_1RA0RC_1LE1RF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0RD_1LA0LC_1RE1LF_1RC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6826_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0LD_1RA0RC_1LE1RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0RD_1LA0LC_1RE1LF_1LC0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE0LF_1LF0LC_1RG0RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LD_0RE0RF_1RF0RC_1LG0LG_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_12 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_0LE1LE_1RF1LD_0RF1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RE_0RE1RE_1LF1RD_0LF1RG_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_13 : ~halts (TM_from_str "1RB---_1LC0LE_0LF0LD_0RA1LE_1RC0LB_1RG0RF_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RF0RD_0LA1RE_1LC0RB_1LG0LF_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_14 : ~halts (TM_from_str "1RB---_1LC0LF_0LG0RD_0RA1RE_1LB0RC_0LE0LD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RG0LD_0LA1LE_1RB0LC_0RE0RD_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_15 : ~halts (TM_from_str "1RB---_1LC0LF_0LG0RD_0RA1RE_1LB0RC_0LE1RB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RG0LD_0LA1LE_1RB0LC_0RE1LB_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_16 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1RD_0LE0RB_0RG1LF_1LA1RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1LD_0RE0LB_0LG1RF_1RA1LG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_17 : ~halts (TM_from_str "1RB---_1LC0LF_1LG0RD_0RA1RE_1LB0RC_0LE1RB_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RG0LD_0LA1LE_1RB0LC_0RE1LB_1LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_18 : ~halts (TM_from_str "1RB---_1LC0LF_1LG0RD_0RA1RE_1LB0RC_0LE1RB_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RG0LD_0LA1LE_1RB0LC_0RE1LB_1LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_19 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0RD_1RE0LD_1LF0LG_0RB1LA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG0LD_1LE0RD_1RF0RG_0LB1RA_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_20 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RA1LC_1RF0LD_0RG1RE_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_1LA1RC_1LF0RD_0LG1LE_0LD1LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_1RE1LG_0RB1LA_1LE0LD_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_1LE1RG_0LB1RA_1RE0RD_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LA_1LG1RF_1RG0RD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RA_1RG1LF_1LG0LD_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_23 : ~halts (TM_from_str "1RB---_1LC1LE_1RE0LD_1RA1LB_1RF1RC_0RD1RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LE0RD_1LA1RB_1LF1LC_0LD1LG_0LC0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6826_24 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_1LG0LF_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_1RG0RF_0LA0RC_0LF1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
