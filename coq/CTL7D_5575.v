(* CTL7D_5575.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5575) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_00 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_1RA1RE_1LF1RD_0LF1LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0RD_1LA1LE_1RF1LD_0RF1RG_0LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1LA_0RE0RB_1LE0RF_1LB0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1RA_0LE0LB_1RE0LF_1RB0LG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LB0LG_1LF0LC_1RC1RF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RB0RG_1RF0RC_1LC1LF_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_0RF0RB_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_0LF0LB_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0LB_0RF0RA_1RG1LB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0RB_0LF0LA_1LG1RB_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_05 : ~halts (TM_from_str "1RB---_1LC1RC_0LG0LD_1RE0LD_0RF0RC_0LB1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG0RD_1LE0RD_0LF0LC_0RB1LG_0LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_06 : ~halts (TM_from_str "1RB---_1LC1RD_0RB0LC_1RE1LD_1RA1RF_1RA1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LB0RC_1LE1RD_1LA1LF_1LA1RG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LB_0RC1RE_1RA0RE_1LG1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD1RB_0LC1LE_1LA0LE_1RG1LB_0RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LG1LD_0RE0LC_1RG1RF_1LC1RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RG1RD_0LE0RC_1LG1LF_1RC1LE_1LB0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LF1LE_0LF0LE_0RG0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LG_1RF1RE_0RF0RE_0LG0RD_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RE_0LG0LC_0RB0RE_1LG1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LE_0RG0RC_0LB0LE_1RG1RE_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_11 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LE1RE_0RA1LB_0LD0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LB_0RE1LE_0LA1RB_0RD0RG_0RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_0RF0LE_1LG0LD_1RB0RD_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_0LF0RE_1RG0RD_1LB0LD_0RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_13 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_1RC0LE_0RG1LF_1LG0LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LB_1LC0RE_0LG1RF_1RG0RD_1RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_14 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RF1RE_0RA1LC_1LG1RD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1LF1LE_0LA1RC_1RG1LD_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_15 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_1LG1LE_0RE1LA_0RB0RD_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_1RG1RE_0LE1RA_0LB0LD_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_16 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RE_0RE1LD_1LA1RF_1RG0LD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LE_0LE1RD_1RA1LF_1LG0RD_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_17 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1RG_0LE0LD_1LF0RA_0RE1LG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD1LG_0RE0RD_1RF0LA_0LE1RG_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_18 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LF_0RB0LE_0LC1LF_1LG0RF_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RF_0LB0RE_0RC1RF_1RG0LF_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5575_19 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LF_0RB0LE_0LC1RE_1LG0RF_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RF_0LB0RE_0RC1LE_1RG0LF_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_20 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC1RF_0RB1LA_1RD0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LE_1RC1LF_0LB1RA_1LD0RA_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_21 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1RE_1RD0LA_1LC0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1LE_1LD0RA_1RC0LB_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1RD_0RB---_1RG0RE_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA1LD_0LB---_1LG0LE_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_23 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_0RG1RE_0LF0LE_0RC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_1LD1RA_0LG1LE_0RF0RE_0LC1LA_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5575_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_0LC1RE_0LB0RG_0RB1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_0RC1LE_0RB0LG_0LB1LA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
