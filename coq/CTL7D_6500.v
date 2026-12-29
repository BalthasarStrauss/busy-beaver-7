(* CTL7D_6500.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6500) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_00 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1LB_1RE0LC_1RC0RF_0RD0LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1RB_1LE0RC_1LC0LF_0LD0RD_1RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_01 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0LD_0RB1RG_1RF0RF_1RA0RD_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD0RD_0LB1LG_1LF0LF_1LA0LD_1RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RA_1RE1RF_0RF0LB_0LG0RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LA_1LE1LF_0LF0RB_0RG0LA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LD_0RF0LD_1LG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RD_0LF0RD_1RG1LA_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LC_0RE0RB_0RG0LF_1LE0LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RC_0LE0LB_0LG0RF_1RE0RF_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_05 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_1LC1LF_0RG0LD_1LB0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_1RC1RF_0LG0RD_1RB0RF_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6500_06 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_0RE1RB_1RF0RF_1LG0LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_0LE1LB_1LF0LF_1RG0RC_0RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6500_07 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_0RE1RB_1RF1RA_1LG0LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_0LE1LB_1LF1LA_1RG0RC_0RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_08 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LF_1LE0RA_0LF0LE_0RA0RC_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RF_1RE0LA_0RF0RE_0LA0LC_0LD0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_09 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LB_0RA0RE_1RF1RD_0LB1LG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RB_0LA0LE_1LF1LD_0RB1RG_1LD1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6500_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG1LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG1RE_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6500_11 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1LD_1RC0LD_1RG1LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LF_1RE1RD_1LC0RD_1LG1RE_0LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_12 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LB_0RE0RG_1LE1LF_0LB0LA_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RB_0LE0LG_1RE1RF_0RB0RA_0LA1RB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LF_1RF0LE_1LD0LB_1LD0LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RF_1LF0RE_1RD0RB_1RD0RG_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LF_1RF0LE_1LD0LF_1LD0LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RF_1LF0RE_1RD0RF_1RD0RG_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_15 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LG_1RE0LE_1LD0LF_1LD0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RG_1LE0RE_1RD0RF_1RD0LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_16 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RA_1LE1RG_0LF1LE_1RB0LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0LA_1RE1LG_0RF1RE_1LB0RG_0RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_0RE1LF_1LB0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_0LE1RF_1RB0RF_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_18 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RD1LE_1LB0LE_1LD0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LD1RE_1RB0RE_1RD0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_19 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RE1LE_1LB0LC_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LE1RE_1RB0RC_1RC0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_20 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD0LD_1LA1RE_0RB0RG_1LD0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD0RD_1RA1LE_0LB0LG_1RD0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6500_21 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1LC_0LE0LD_0RF1RA_1RD---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LD1RC_0RE0RD_0LF1LA_1LD---_1LE1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6500_22 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_23 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RG_1LB1LF_0LA0LA_1RD1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD0LG_1RB1RF_0RA0RA_1LD1LC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6500_24 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE0LC_1RF---_1RG0RA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE0RC_1LF---_1LG0LA_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
