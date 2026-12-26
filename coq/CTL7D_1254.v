(* CTL7D_1254.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1254) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_00 : ~halts (TM_from_str "1RB1LG_0LC1RE_---1LD_0LE0LB_0RF0LA_1RB0LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_---1RD_0RE0RB_0LF0RA_1LB0RG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_01 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0LD_1LA0RF_1LF0RB_1RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0RD_1RA0LF_1RF0LB_1LD0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_02 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0RB_1LA0RF_1LF0RB_1RD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0LB_1RA0LF_1RF0LB_1LD0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_03 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0RB_1LA0RF_1LF0RB_1RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0LB_1RA0LF_1RF0LB_1LD0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_04 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD1LB_1LA0RF_1LF0RB_1RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD1RB_1RA0LF_1RF0LB_1LD0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_05 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LE1LD_1LA0LD_1RF0RC_0RD1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RE1RD_1RA0RD_1LF0LC_0LD1LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA0LD_1LE0LB_1LA1LD_---0RC_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0LA0RD_1RE0RB_1RA1RD_---0LC_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_07 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RG1LD_1LE0LB_1RF1LC_1RD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_1LG1RD_1RE0RB_1LF1RC_1LD1LA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_08 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1RE1RB_1LF0LE_0RF1RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1LE1LB_1RF0RE_0LF1LA_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1RE1RC_1LF1RB_0LA0LE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1LE1LC_1RF1LB_0RA0RE_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1RE1RC_1LF1RB_0RA0LE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1LE1LC_1RF1LB_0LA0RE_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_11 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1RE1RC_1LF1RB_1LD0LE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1LE1LC_1RF1LB_1RD0RE_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_12 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1RE1RC_1LF1RB_1LG0LE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1LE1LC_1RF1LB_1RG0RE_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_13 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LF_1RE1RD_1LC0RA_0LE0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RF_1LE1LD_1RC0LA_0RE0RA_1RE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_14 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE0LB_0LA1LC_1RC0LD_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1RE0RB_0RA1RC_1LC0RD_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_15 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE0LE_1LF0LF_0LA1LB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1RE0RE_1RF0RF_0RA1RB_1RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_16 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE0RD_0LA1LC_1RC0LD_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1RE0LD_0RA1RC_1LC0RD_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1254_17 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE1RG_0LA0LE_1RD0LD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1RE1LG_0RA0RE_1LD0RD_0LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_18 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1LE1RF_1LF0LG_0RE0LC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_1RE1LF_1RF0RG_0LE0RC_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_19 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1LE1RF_1LF0LG_0RE0RC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_1RE1LF_1RF0RG_0LE0LC_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_20 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RC_1LE0RF_1LF1LB_0LA1LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LC_1RE0LF_1RF1RB_0RA1RG_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_21 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0LA_1RE0LD_1LF1LD_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0RA_1LE0RD_1RF1RD_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_22 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0LC_0RE1LG_1LF1RD_0LA1LB_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0RC_0LE1RG_1RF1LD_0RA1RB_0RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_23 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE1RA_1LC1RF_1LD1LF_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE1LA_1RC1LF_1RD1RF_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1254_24 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LD_1RE0LG_1LF0LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RD_1LE0RG_1RF0RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
