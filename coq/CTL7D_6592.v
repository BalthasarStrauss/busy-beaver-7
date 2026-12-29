(* CTL7D_6592.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6592) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LF_0RE0RA_1LF1RF_0LG0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RF_0LE0LA_1RF1LF_0RG0LE_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1RE0LD_1RF1LD_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LA1RD_1LE0RD_1LF1RD_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RA_1RE0LA_0RF0LB_0LG0RA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LA_1LE0RA_0LF0RB_0RG0LA_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RA_1LE1RB_0LB0LD_0LB1LG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LA_1RE1LB_0RB0RD_0RB1RG_1LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_04 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RG_0RB0LE_0LE1LF_1LA0LF_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LG_0LB0RE_0RE1RF_1RA0RF_0LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_05 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1RE0LF_0RF0RA_0RG1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1LE0RF_0LF0LA_0LG1RD_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6592_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0LD0RB_1LF1RD_1LA0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_0RD0LB_1RF1LD_1RA0RG_1RE0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6592_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RD_0RG1LE_1LF0LB_1RB0RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1LD_0LG1RE_1RF0RB_1LB0LE_1LE0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_08 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LG_1RE1LE_0RG0LF_1LB0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RG_1LE1RE_0LG0RF_1RB0RF_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_09 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1LE1RE_0LF0RD_1RB0LE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1RE1LE_0RF0LD_1LB0RE_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RC0RE_1RA0LF_1LG0LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LC0LE_1LA0RF_1RG0RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE1RE_0LF0RD_1RB0LE_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE1LE_0RF0LD_1LB0RE_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE1RE_0LF0RD_1RB0LE_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE1LE_0RF0LD_1LB0RE_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RC1LC_0LE0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LC1RC_0RE0LA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_0RA1LF_0LE0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_0LA1RF_0RE0RC_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_15 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1LA0LE_0LC1RF_0RB1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1RA0RE_0RC1LF_0LB1LG_0LA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_16 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RE_0LE0RE_0RA1LF_0LD---_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LE_0RE0LE_0LA1RF_0RD---_0LC0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6592_17 : ~halts (TM_from_str "1RB0LA_1LC1RA_0RA0LD_0LE0RE_1LF1LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0LA0RD_0RE0LE_1RF1RB_0LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6592_18 : ~halts (TM_from_str "1RB0LB_1LC1RB_---0LD_1LE0RF_1RF0LE_1LG0RD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_---0RD_1RE0LF_1LF0RE_1RG0LD_0RD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LD_0RE0RG_1LF1RF_1LA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RD_0LE0LG_1RF1LF_1RA---_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_20 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LB_0RE0LB_1RF---_1LG0RF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RB_0LE0RB_1LF---_1RG0LF_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_21 : ~halts (TM_from_str "1RB0LC_1LB1RA_---1RD_0LE0LA_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_---1LD_0RE0RA_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6592_22 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1RE0LG_1RF1RE_0LA---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1LE0RG_1LF1LE_0RA---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_23 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RE_1LA0LA_1RB0RF_1LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LE_1RA0RA_1LB0LF_1RG0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6592_24 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1RA_0LF0LG_1RA1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1LA_0RF0RG_1LA1RF_0LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
