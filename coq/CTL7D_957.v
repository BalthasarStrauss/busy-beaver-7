(* CTL7D_957.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 957) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_00 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_0RG1RA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_0LG1LA_1LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_957_01 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_1LE1RD_1LA1RF_0RD0RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_1RE1LD_1RA1LF_0LD0LG_1RA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE1RC_1RF0RA_0LC0RB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1LE1LC_1LF0LA_0RC0LB_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_957_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LD_1RE0LF_1RB1RG_0RE0LE_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LD0RD_1LE0RF_1LB1LG_0LE0RE_0RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_1RG0LE_1LE1RF_0LC1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_1LG0RE_1RE1LF_0RC1RF_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1LE0RF_1LF0LB_1LA1RD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG0RD_1RE0LF_1RF0RB_1RA1LD_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_06 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_0LE1LG_0RC1RG_1RB0RA_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_0RE1RG_0LC1LG_1LB0LA_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LE_0LA0LC_1RG0RB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA1RE_0RA0RC_1LG0LB_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_1LC0RF_1RA0LB_0LE0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE1RD_1RC0LF_1LA0RB_0RE0LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE0LG_0LE1RA_0RC0RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG0RD_1LE0RG_0RE1LA_0LC0LC_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE0LF_1LF0LD_0RB1LE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE0RF_1RF0RD_0LB1RE_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_1LE1RF_0LF0RC_1RA0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF1RD_1RE1LF_0RF0LC_1LA0RC_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_12 : ~halts (TM_from_str "1RB---_1LC1LD_1RB0LB_0LC1RE_1RG1RF_0RE1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LB0RB_0RC1LE_1LG1LF_0LE1LA_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_13 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0LC_1LE0RF_0LB0RG_1LB1RD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0LD0RC_1RE0LF_0RB0LG_1RB1LD_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LA0RE_0RB0LF_1LG1LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RA0LE_0LB0RF_1RG1RG_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_15 : ~halts (TM_from_str "1RB---_1LC1RD_0LA0RD_0RF1RE_1LF0RC_1LG1LE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA0LD_0LF1LE_1RF0LC_1RG1RE_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_16 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LG_1RF1RA_1RG1RA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RG_1LF1LA_1LG1LA_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_17 : ~halts (TM_from_str "1RB---_1LC1RE_1RE1LD_1LB0LC_1RG0RF_1RA0RB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LE1RD_1RB0RC_1LG0LF_1LA0LB_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_18 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_1LE0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_1RE0LG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_19 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_1RD1LB_0LD0LE_1RA0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0LD_1LD1RB_0RD0RE_1LA0LG_0RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_20 : ~halts (TM_from_str "1RB---_1LC1RF_1LE1LD_0RE0LB_0RB1LB_0LD0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE1RD_0LE0RB_0LB1RB_0RD0LG_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_21 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0LD_1LE0LB_1RB1LG_0RE0RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG0RD_1RE0RB_1LB1RG_0LE0LA_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_22 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0LE1LD_1LA0LG_0RE1RC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_0RE1RD_1RA0RG_0LE1LC_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_23 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_0RE1LB_0RG1RF_1RA0LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_0LE1RB_0LG1LF_1LA0RG_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_957_24 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RG1RB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LG1LB_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
