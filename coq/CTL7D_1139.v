(* CTL7D_1139.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1139) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_00 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RE_1LB1LF_1RD1RG_0LB0RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LE_1RB1RF_1LD1LG_0RB0LC_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_01 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LB_1LB0RG_0LE1LF_0LA0LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RB_1RB0LG_0RE1RF_0RA0RF_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1139_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LB1RF_1LD1LF_0LE0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RB1LF_1RD1RF_0RE0LG_0LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_03 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LE0RB_1LF0LB_1RG0LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1RE0LB_1RF0RB_1LG0RE_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1139_04 : ~halts (TM_from_str "1RB---_1RC0LF_0LD1RE_1RF0RE_0RC0RG_1LB0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD1LE_1LF0LE_0LC0LG_1RB0RD_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RC_0RB0LE_0RG1LD_1RA1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LC_0LB0RE_0LG1RD_1LA1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_06 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_0LE1LD_1RB1LE_1RG0RD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LF_0RE1RD_1LB1RE_1LG0LD_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1RE1RC_1LF1RB_0LG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LF_1LE1LC_1RF1LB_0RG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1LG_1LE1RG_0LF0LE_1LA1LG_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1RG_1RE1LG_0RF0RE_1RA1RG_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1LE_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_10 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RA_1LE0RG_0LF0LD_1LB0LE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LA_1RE0LG_0RF0RD_1RB0RE_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_12 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1RE1LB_1LF1LG_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RE_1LE1RB_1RF1RG_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1139_13 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_1LE0LC_1RB0LD_0LG0RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RF_1RE0RC_1LB0RD_0RG0LA_1LD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_14 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LE_0RE1LC_1RF0RG_0RA0LD_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RE_0LE1RC_1LF0LG_0LA0RD_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1139_15 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LF_0RE0LB_1RF0LA_1LG1RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RF_0LE0RB_1LF0RA_1RG1LA_1RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_16 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LG_1RE1RA_0LF0LG_1RB1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RG_1LE1LA_0RF0RG_1LB1RF_1RG0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_17 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_0LA1LE_0RG0LF_1RA0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LE_0RA1RE_0LG0RF_1LA0RE_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_1RB0LE_1LC0LE_1RG0RA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_1LB0RE_1RC0RE_1LG0LA_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF0LG_1RA0LF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_0RF0RG_1LA0RF_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0LE1LD_0RB0LG_0RG1RC_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0RE1RD_0LB0RG_0LG1LC_0RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1139_21 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1LG0LE_1RD0RA_0RG1RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1RG0RE_1LD0LA_0LG1LB_0LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_22 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RC_0LE0LD_0RB1LF_1LA1LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LC_0RE0RD_0LB1RF_1RA1RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_23 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LC_0LC1LE_0RA0LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1RC_0RC1RE_0LA0RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1139_24 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LC_1LE0RF_0LF1LE_1RF1RB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RC_1RE0LF_0RF1RE_1LF1LB_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
