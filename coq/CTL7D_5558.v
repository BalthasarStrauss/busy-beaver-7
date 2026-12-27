(* CTL7D_5558.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5558) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_00 : ~halts (TM_from_str "1RB---_1LC1LF_1LB0LD_1RE1LE_1RC1RF_0RG0RF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RB0RD_1LE1RE_1LC1LF_0LG0LF_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_0RE1LG_0RF1RE_1LB0LD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_0LE1RG_0LF1LE_1RB0RD_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_0RD1LE_1LB1LD_1RA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_0LD1RE_1RB1RD_1LA0LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5558_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF0LB_0RG1LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF0RB_0LG1RB_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1LD_1LE0LC_1LC1LA_1RF0RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF1RD_1RE0RC_1RC1RA_1LF0LG_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1LE0LC_0RF1RB_0RG0RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG1RD_1RE0RC_0LF1LB_0LG0LB_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE1RE_1RF0LG_0LG1RB_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE1LE_1LF0RG_0RG1LB_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_0RC0LE_0LD0LF_1LB1LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_0LC0RE_0RD0RF_1RB1RD_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_08 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_1RE1RF_1LF1RB_0RA1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LE_1LE1LF_1RF1LB_0LA1RG_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_09 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE0RC_0LD0LF_1LA1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE0LC_0RD0RF_1RA1RF_0LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_10 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RF0LE_0LB1LB_1RA0RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_0LF0RE_0RB1RB_1LA0LG_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_11 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1LE_1RE1LD_0LF0LC_0RF0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1RE_1LE1RD_0RF0RC_0LF0LG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_12 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LG_1RE0LA_1LF0LC_1LA0LE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD0RG_1LE0RA_1RF0RC_1RA0RE_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_13 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LD_0RE0RD_1LF1LG_0LF1RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RD_0LE0LD_1RF1RG_0RF1LB_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_14 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RB_1LE0LF_0RB0LD_0LG0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LB_1RE0RF_0LB0RD_0RG0LB_1RE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RB_1RB1LE_0RA0LF_1LG1LF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LB_1LB1RE_0LA0RF_1RG1RF_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LA1LE_1LF1LF_1LG0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RA1RE_1RF1RF_1RG0LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_17 : ~halts (TM_from_str "1RB0LA_0LC1RG_0RD1LC_---1RE_0RF0RA_0LG1RD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LG_0LD1RC_---1LE_0LF0LA_0RG1LD_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5558_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC1RF_0RB1LA_1RD0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LE_1RC1LF_0LB1RA_1LD0RA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5558_19 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RD_1LA0RE_0RC0RG_1RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LD_1RA0LE_0LC0LG_1LA1LF_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_20 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RB_0LE---_0RG0LF_1LE1LA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LB_0RE---_0LG0RF_1RE1RA_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LG0LD_0RE1RD_1LF0RB_1LA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RG0RD_0LE1LD_1RF0LB_1RA0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5558_22 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LB1RD_0RF1LE_1RF0LE_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RB1LD_0LF1RE_1LF0RE_0LC0LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_23 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA0LG_1LC1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LD_0LB1RE_1RA0RG_1RC1LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5558_24 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0LF_0RE0LA_1LF1RE_0LG1LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD0RF_0LE0RA_1RF1LE_0RG1RC_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
