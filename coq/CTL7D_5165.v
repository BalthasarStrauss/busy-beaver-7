(* CTL7D_5165.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5165) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1RG_0LE1RF_1LF1RF_1RE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1LG_0RE1LF_1RF1LF_1LE0RA_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_0RE0LB_1LF0RF_0LG---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_0LE0RB_1RF0LF_0RG---_1RA1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LB_1LE0RG_0LA---_1LD0LC_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RB_1RE0LG_0RA---_1RD0RC_0LD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_03 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RE1LD_1LB0RA_0RG1LF_1LE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LE1RD_1RB0LA_0LG1RF_1RE0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE1LC_1LA0LA_0RE0LG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE1RC_1RA0RA_0LE0RG_1LE1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE1RG_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE1LG_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA0RA_0LF0RA_0RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA0LA_0RF0LA_0LG1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LE0LD_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RE0RD_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_08 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RE0RD_1RC0LD_1LA0RG_1RA1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1LE0LD_1LC0RD_1RA0LG_1LA1RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_09 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0LC_1LE0RG_0LB0LA_1LD---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0RC_1RE0LG_0RB0RA_1RD---_1LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RG_0RE0RA_1RF1RA_1LA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD1LG_0LE0LA_1LF1LA_1RA0RA_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_11 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RG_0LA0LE_0RA1LA_1RE1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LG_0RA0RE_0LA1RA_1LE1RD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RD---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LD---_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_1RB---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_1LB---_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LF0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RF0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_17 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RA_1RE0RG_1LA1RB_1RA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD1LA_1LE0LG_1RA1LB_1LA0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LA_0RG1LB_0RA1LC_1RD1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0RA_0LG1RB_0LA1RC_1LD1LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_19 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_1LC0LC_0RD0LF_0RA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_1RC0RC_0LD0RF_0LA0RC_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LF_1RE0LB_1LC0RA_1LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RF_1LE0RB_1RC0LA_1RA1RB_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_21 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD---_1LD0LE_1LF0LA_1RB1RD_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD---_1RD0RE_1RF0RA_1LB1LD_1LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_22 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LC_1LE0RA_1LF0LE_0LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1LD1RC_1RE0LA_1RF0RE_0RA0RC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5165_23 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RA_1LE1RD_1LA0LD_0RB1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1LA_1RE1LD_1RA0RD_0LB1LB_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5165_24 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1LE1LA_1RF0RF_1LD0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1RE1RA_1LF0LF_1RD0RB_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
