(* CTL7D_4548.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4548) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_00 : ~halts (TM_from_str "1RB---_0LC1RD_0RE1LA_1LE0RE_0RB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LE1RA_1RE0LE_0LB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LF_1LE1RG_0RB1LF_1LA1RG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RF_1RE1LG_0LB1RF_1RA1LG_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD0LE_1LF0LD_0LA1LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD0RE_1RF0RD_0RA1RE_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_03 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD0LE_1LF1LA_0LA1LE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD0RE_1RF1RA_0RA1RE_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1LD1LE_1RC1LA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_1RD1RE_1LC1RA_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_0LD1RC_1LA1RF_1LG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RE_0RD1LC_1RA1LF_1RG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_06 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_0LD1LE_0LA0LE_1RG0RG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_0RD1RE_0RA0RE_1LG0LG_0RB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_07 : ~halts (TM_from_str "1RB---_0RC1RA_0LD1RF_1RE0LF_0LF0RD_1LD1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD1LF_1LE0RF_0RF0LD_1RD1RG_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1LB_0LG1RE_1LG0RF_0RD1RA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD1RB_0RG1LE_1RG0LF_0LD1LA_0LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4548_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LF0LD_1LA1RE_0RE0RB_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RF0RD_1RA1LE_0LE0LB_0RF1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_10 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LA_1LA1RE_0RE0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RF1RA_1RA1LE_0LE0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4548_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LF0LD_1LA1RE_0RE0RC_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RF0RD_1RA1LE_0LE0LC_0RF1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0LC_1LE0RF_0RB0LE_1LG0LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA0RC_1RE0LF_0LB0RE_1RG0RC_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_1LF0RE_1LG0LC_0RB0LF_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_1RF0LE_1RG0RC_0LB0RF_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_14 : ~halts (TM_from_str "1RB---_1LC1LD_1RF0RD_1LB0RE_1RD0LF_0LB0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LF0LD_1RB0LE_1LD0RF_0RB0LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4548_15 : ~halts (TM_from_str "1RB---_1LC1RD_1RE1LA_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE1RA_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_16 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1LD_1LA0LD_1LF0RB_0LC0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1RD_1RA0RD_1RF0LB_0RC0RG_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_17 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1RD_1LA0LD_0LF0RB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1LD_1RA0RD_0RF0LB_1RG0LF_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_18 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RE_0RE1RG_1LF0LA_1LF0LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD0LE_0LE1LG_1RF0RA_1RF0RG_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_19 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LE_0LE0RB_0LF1LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RE_0RE0LB_0RF1RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_20 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LB_0LF0LE_0RB1LF_1RG0LD_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RB_0RF0RE_0LB1RF_1LG0RD_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_21 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_0LD1LE_0LF1LA_1RF0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LG_0RD1RE_0RF1RA_1LF0RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_22 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0LD_1RE---_1RF0RD_0RF0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0RD_1LE---_1LF0LD_0LF0LB_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_23 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0LD_0RE---_1LF1LA_1RF0RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0RD_0LE---_1RF1RA_1LF0LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4548_24 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RF1LD_0RE---_1LF0LC_0RG1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LF1RD_0LE---_1RF0RC_0LG1RA_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
