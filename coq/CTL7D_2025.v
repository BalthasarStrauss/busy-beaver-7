(* CTL7D_2025.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2025) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_00 : ~halts (TM_from_str "1RB1RG_1LC---_0RF0LD_1LE0RE_1LF0LB_0RA0LE_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LF0RD_1RE0LE_1RF0RB_0LA0RE_1LC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_01 : ~halts (TM_from_str "1RB1RG_1LC---_0RF0LD_1LE0RE_1LF0LB_0RA0LE_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LF0RD_1RE0LE_1RF0RB_0LA0RE_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_02 : ~halts (TM_from_str "1RB1RG_1LC---_1LA0LD_1LE0LG_1RF1LE_1LG0RE_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RA0RD_1RE0RG_1LF1RE_1RG0LE_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LB0LD_1RE1LF_1LD0LC_0RA1LE_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RB0RD_1LE1RF_1RD0RC_0LA1RE_0LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LB1LD_1LE0LE_1LF0RC_1RA0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RB1RD_1RE0RE_1RF0LC_1LA0RD_0LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2025_05 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0LC_0RE1LE_1LC1RF_1RF0RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0RC_0LE1RE_1RC1LF_1LF0LA_1RC0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_06 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0LD_1RE0LF_1LD0LC_1RG0LD_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0RD_1LE0RF_1RD0RC_1LG0RD_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_07 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0LD_1RE0LF_1LD0LC_1RG0RE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0RD_1LE0RF_1RD0RC_1LG0LE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_08 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0RC_1LE0LC_1RF0LD_1RA0RE_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0LC_1RE0RC_1LF0RD_1LA0LE_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_09 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0RD_0LE1LB_1RF0LC_0RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0LD_0RE1RB_1LF0RC_0LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_10 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LC_0LE1LB_1RF0LC_0RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RC_0RE1RB_1LF0RC_0LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_11 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LC_1RE0LF_0RA0LD_0LG0RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RC_1LE0RF_0LA0RD_0RG0LC_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_12 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LD_0LE0LC_1RF1RB_0RA1LA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RD_0RE0RC_1LF1LB_0LA1RA_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_13 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LD_0LE0LC_1RF1RB_0RA1RF_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RD_0RE0RC_1LF1LB_0LA1LF_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_14 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0LD_0LE0LD_0RF1LC_1RE1LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RE0RD_0RE0RD_0LF1RC_1LE1RG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_15 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0LD_1LC0RC_0LF0RD_1RG1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RE0RD_1RC0LC_0RF0LD_1LG1RE_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_16 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0LD_1LC1RB_1LF0LE_0RG1RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RE0RD_1RC1LB_1RF0RE_0LG1LA_1RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_17 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0LD_1LC1RD_1LF0LE_0RG1RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RE0RD_1RC1LD_1RF0RE_0LG1LA_1RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_18 : ~halts (TM_from_str "1RB1RG_1LC---_1LF0RD_1RA0RE_1RC0LE_1LG0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RF0LD_1LA0LE_1LC0RE_1RG0RG_1RE1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_19 : ~halts (TM_from_str "1RB1RG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_20 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE0LA_1LF0RF_1LC0RC_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1RE0RA_1RF0LF_1RC0LC_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_21 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE0RG_1LF1LC_1RD0RC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1RE0LG_1RF1RC_1LD0LC_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_22 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE1LF_0LF1LD_1LG1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1RE1RF_0RF1RD_1RG1RE_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_23 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE1LF_0LF1LD_1RG1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1RE1RF_0RF1RD_1LG1RE_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2025_24 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1RE0LA_1RE0RF_0LC1RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1LE0RA_1LE0LF_0RC1LF_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
