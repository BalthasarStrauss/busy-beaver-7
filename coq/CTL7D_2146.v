(* CTL7D_2146.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2146) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RF1LD_0RE0LB_1RA1RE_0LD1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LF1RD_0LE0RB_1LA1LE_0RD1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_01 : ~halts (TM_from_str "1RB1RG_1LC1RG_---1LD_0LE1LG_1LF0LB_0RD0LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_---1RD_0RE1RG_1RF0RB_0LD0RF_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_02 : ~halts (TM_from_str "1RB1RG_1LC1RG_---1LD_0LE1RG_1LF0LB_0RD0LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_---1RD_0RE1LG_1RF0RB_0LD0RF_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_03 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LD0LB_1RE0LC_---0RF_1RE0RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_1RD0RB_1LE0RC_---0LF_1LE0LA_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_04 : ~halts (TM_from_str "1RB1RG_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_05 : ~halts (TM_from_str "1RB1RG_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_06 : ~halts (TM_from_str "1RB1RG_1RC---_0LC1RD_1LE1RG_0LF1LF_1RC0LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RC1LD_1RE1LG_0RF1RF_1LC0RE_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_07 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RF0LE_1LD1LE_0RA0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LD_1LF0RE_1RD1RE_0LA0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_08 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RF0LE_1LD1LE_0RA0RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LD_1LF0RE_1RD1RE_0LA0LG_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_09 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_1RD0RE_1LF1RA_1LG0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LE_1LD0LE_1RF1LA_1RG0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_10 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RF_1RE0LE_1LC0LF_1RA1RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LF_1LE0RE_1RC0RF_1LA1LG_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_11 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LC_0RD1LE_1RG0LF_1RC1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RC_0LD1RE_1LG0RF_1LC1RF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_12 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LE_1RF0LC_0LA1LD_0RD1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RE_1LF0RC_0RA1RD_0LD1LA_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_13 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LF_1RA1LE_0LC1LF_1LD0RA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RF_1LA1RE_0RC1RF_1RD0LA_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_14 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LF_1RA1LE_0LC1LF_1LD0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RF_1LA1RE_0RC1RF_1RD0LA_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_15 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LE_1RE0LE_0LF0RC_1LG1LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RE_1LE0RE_0RF0LC_1RG1RE_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_16 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LE_1RE1RA_1LF0LE_1LC1LF_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RE_1LE1LA_1RF0RE_1RC1RF_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_17 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_1LE1RA_1LF1LE_1LB1RD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0LF_1RE1LA_1RF1RE_1RB1LD_0RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_18 : ~halts (TM_from_str "1RB1RG_1RC---_1LC1LD_1LE0LD_1LF0RC_0RA1RA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RC1RD_1RE0RD_1RF0LC_0LA1LA_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_19 : ~halts (TM_from_str "1RB1RG_1RC---_1LC1LD_1LE0LD_1LF1LE_0RA1RA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RC1RD_1RE0RD_1RF1RE_0LA1LA_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2146_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0LE_1LE1LC_1RF0LD_1RA0RE_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0RE_1RE1RC_1LF0RD_1LA0LE_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0LG_1LF1LE_1LG1LD_0RA0LE_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0RG_1RF1RE_1RG1RD_0LA0RE_1LF1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_22 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RA_0LE0LD_1RE1LF_1LD1RC_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LA_0RE0RD_1LE1RF_1RD1LC_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RD_1LE1LC_1LF0LD_1RF0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LD_1RE1RC_1RF0RD_1LF0LA_1RD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2146_24 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LA1LC_0LA0RF_0RB1RE_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RA1RC_0RA0LF_0LB1LE_0RG0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
