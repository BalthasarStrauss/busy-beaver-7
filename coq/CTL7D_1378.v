(* CTL7D_1378.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1378) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_00 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RB_0RB1RC_0LF0LD_1RG0RC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE0LB_0LB1LC_0RF0RD_1LG0LC_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_01 : ~halts (TM_from_str "1RB---_1LC1RD_1LD1LB_1LE0RD_1RB0LF_0LG0LE_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD1RB_1RE0LD_1LB0RF_0RG0RE_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_02 : ~halts (TM_from_str "1RB---_1LC1RE_1RA0LD_1LE1LF_0LC0RG_1LG1LD_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LA0RD_1RE1RF_0RC0LG_1RG1RD_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_03 : ~halts (TM_from_str "1RB---_1LC1RE_1RE1LD_1LC0LC_1LC1RF_0RG0RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LE1RD_1RC0RC_1RC1LF_0LG0LB_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_1RA0LC_1LF0RC_1RC1LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_1LA0RC_1RF0LC_1LC1RF_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_1RA0LC_1RF1LE_1RA0RB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_1LA0RC_1LF1RE_1LA0LB_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LC_0RC0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RC_0LC0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1378_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LC_1LG0RD_1RE1RA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_0LB0RC_1RG0LD_1LE1LA_1RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LF1LD_1RE0LG_0RG1RB_1RA0LD_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RF1RD_1LE0RG_0LG1LB_1LA0RD_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_09 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1LC_0LF1LE_1LD0LD_0RA0LC_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LD1RC_0RF1RE_1RD0RD_0LA0RC_1LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_10 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RF_0LE1RA_1RF1LG_0LG0RC_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD1LF_0RE1LA_1LF1RG_0RG0LC_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_11 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RG_1LE0RB_0RB0LF_0LG1LF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LG_1RE0LB_0LB0RF_0RG1RF_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_12 : ~halts (TM_from_str "1RB---_1RC0LC_1LB0LD_0LB1RE_1RF0RA_0RG1LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RB0RD_0RB1LE_1LF0LA_0LG1RD_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1RG0LE_1LB1LF_0LD1LA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LG_1LG0RE_1RB1RF_0RD1RA_0LB0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_14 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RB_1LE0RB_1RF0LD_1LG1LF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0LB_1RE0LB_1LF0RD_1RG1RF_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1378_15 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RA_1LB1RF_0LG0RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1LE1LA_1RB1LF_0RG0LD_0LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_16 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG0LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG0RD_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_17 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1LE1RC_1LF0RB_1RA1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LD_1RE1LC_1RF0LB_1LA1RG_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_18 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0RF0LE_1RB0LD_1LA0LA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0LF0RE_1LB0RD_1RA0RA_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_19 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RD_1LE1RE_1RA0RF_1LG1RC_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LD_1RE1LE_1LA0LF_1RG1LC_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_20 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RE_0RE0LF_1LF0RB_0LB1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LE_0LE0RF_1RF0LB_0RB1RD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_21 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LD_1LE0RF_1RB0LF_0RG0LE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1RD_1RE0LF_1LB0RF_0LG0RE_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_22 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1378_23 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_1RB1RE_0RF0LE_1LC0RA_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_1LB1LE_0LF0RE_1RC0LA_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1378_24 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RA_1RE1LD_0LF0RG_0LB1LF_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LA_1LE1RD_0RF0LG_0RB1RF_1LF0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
