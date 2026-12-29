(* CTL7D_002.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1LC_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1RC_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1LF_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1RF_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1RA_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1LA_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1RF_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1LF_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1RG_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1LG_1LG1RA_0LE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_1RE0RB_1LF1RD_1LC0LF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RE_1LE0LB_1RF1LD_1RC0RF_0LD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_06 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RD_1LE1RF_1RG0LD_0LE1RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LD_1RE1LF_1LG0RD_0RE1LA_0LB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_07 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LD_1LE0LG_0LF0RC_0RB1RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RD_1RE0RG_0RF0LC_0LB1LD_1LF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_08 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LA0RF_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA0LE_1RA0LF_1LG---_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_09 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_10 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_11 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LE_1RE1LF_1LC0LC_1RG0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RE_1LE1RF_1RC0RC_1LG0LD_1LA0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RC_1LA0RE_0RF1RE_1LG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LC_1RA0LE_0LF1LE_1RG0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_13 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_0RE1LC_0RD1RC_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LF_0LE1RC_0LD1LC_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RD0LD_1RA1LG_---1RF_0RC0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LD0RD_1LA1RG_---1LF_0LC0LB_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_15 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF0LA_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF0RA_0LG---_0RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_16 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF0LA_0RG---_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF0RA_0LG---_0RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_17 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF0LA_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF0RA_0LG---_0RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_18 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF0LA_0RG---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF0RA_0LG---_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_19 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF0LA_1RG---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF0RA_1LG---_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_20 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF0LA_1RG---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF0RA_1LG---_1RC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_21 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF1RG_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF1LG_0LG---_0RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_22 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF1RG_0RG---_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF1LG_0LG---_0RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_23 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF1RG_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF1LG_0LG---_0RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_24 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RD0LD_1RA0LE_0RF1RG_0RG---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LD0RD_1LA0RE_0LF1LG_0LG---_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
