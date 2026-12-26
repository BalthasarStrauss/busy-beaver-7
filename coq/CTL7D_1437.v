(* CTL7D_1437.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1437) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LC_1RE0LB_1LB0RF_0RE1LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RC_1LE0RB_1RB0LF_0LE1RD_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_01 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_1LE0LG_1LF0LE_0RD0LC_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD1LC_1RE0RG_1RF0RE_0LD0RC_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE0RF_0LB0LE_1RE1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE0LF_0RB0RE_1LE1LG_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LG_0LD0RF_0RA1RE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RG_0RD0LF_0LA1LE_1RC0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1RC_0LE1LD_1RF0LG_0RB0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1LC_0RE1RD_1LF0RG_0LB0LG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1RD_0LE1LD_1RF0LG_0RB0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1LD_0RE1RD_1LF0RG_0LB0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_1LE0LB_0LF0LG_0RA1RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_1RE0RB_0RF0RG_0LA1LB_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_0LE1LA_1LB0LB_1RG0LC_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_0RE1RA_1RB0RB_1LG0RC_0LD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_0LE1RA_1RG1RD_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_0RE1LA_1LG1LD_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_09 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC0RG_0LF0RB_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC0LG_0RF0LB_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_10 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1LE0LC_0RF1LA_1RB0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF1RD_1RE0RC_0LF1RA_1LB0LG_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_1RE1LA_0RB0LF_0LD0LC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF1RD_1LE1RA_0LB0RF_0RD0RC_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_12 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_0LB0RA_1RG0RF_0RC1RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_0RB0LA_1LG0LF_0LC1LG_1LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_13 : ~halts (TM_from_str "1RB---_1LC1LD_0RE0LD_1LB1RG_1RA0LF_0LE1RC_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LE0RD_1RB1LG_1LA0RF_0RE1LC_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1437_14 : ~halts (TM_from_str "1RB---_1LC1LF_0LE1LD_0LB1RE_1RA0RG_1RD1RF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RE1RD_0RB1LE_1LA0LG_1LD1LF_1RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1437_15 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_1RD0RF_0RE1RA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_1LD0LF_0LE1LA_0LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1437_16 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_1RE1LG_0RB1RF_0LB1RA_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD0RC_1LE1RG_0LB1LF_0RB1LA_0RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_17 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_0RA0LG_0RA1RF_1LF1RB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RC_0LA0RG_0LA1LF_1RF1LB_0LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_18 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0LD_1RE0LE_0RB0LG_0RG0RB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RF0RD_1LE0RE_0LB0RG_0LG0LB_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_19 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LC_0RC0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RC_0LC0LG_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_20 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0LD_1RE0RB_1RG0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0RD_1LE0LB_1LG0RF_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_21 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1RB0RD_0RG1RB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1LB0LD_0LG1LB_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_22 : ~halts (TM_from_str "1RB---_1LC1RF_1RA0LD_1LE1RG_0LC0LB_1RD0RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LA0RD_1RE1LG_0RC0RB_1LD0LD_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_23 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RE0RF_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LE0LF_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1437_24 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_---0LF_0LB0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_---0RF_0RB0RF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
