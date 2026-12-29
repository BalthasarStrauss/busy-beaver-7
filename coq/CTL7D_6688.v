(* CTL7D_6688.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6688) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_00 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RD_1LB0RG_1LF0LC_0RG1LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LD_1RB0LG_1RF0RC_0LG1RD_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_01 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_1LE0LG_1LA0LD_1LC0RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_1RE0RG_1RA0RD_1RC0LG_1RF1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_02 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1RE0RB_0RF0RA_0RG1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1LE0LB_0LF0LA_0LG1RD_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LB_1RA1RC_1LE0LF_1RG1LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD1RB_1LA1LC_1RE0RF_1LG1RF_0LB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_04 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1LD_0LA0LD_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LF_1RE1RD_0RA0RD_1LG1RB_0LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_05 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LF_1LG1LE_1LB0LE_1LE0RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RF_1RG1RE_1RB0RE_1RE0LA_0LF1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LE_1RE0LE_1LD1LF_0RD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RE_1LE0RE_1RD1RF_0LD0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_07 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RD_0RE0RA_0LE1RF_1LG0LD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0LD_0LE0LA_0RE1LF_1RG0RD_1RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_0LD0RC_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_0RD0LC_0LG0RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_09 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_1RD1LC_1LB0RA_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_1LD1RC_1RB0LA_0LG0RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_10 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LE_1RA0LC_1LF1RE_1LG0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1RE_1LA0RC_1RF1LE_1RG0LB_0RD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_11 : ~halts (TM_from_str "1RB0LA_0LC0LF_1LE0RD_1LB0RC_1RD0LE_0RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RF_1RE0LD_1RB0LC_1LD0RE_0LD1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_12 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0LE_0RE1RA_0RF1LG_0LF1RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0LD0RE_0LE1LA_0LF1RG_0RF1LG_1RE1LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_13 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD0LD_0LE0RE_1LF1LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1LD0RD_0RE0LE_1RF1RB_0LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_14 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD0LF_1LE0RC_0LD0RC_0LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD0RF_1RE0LC_0RD0LC_0RG---_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_15 : ~halts (TM_from_str "1RB0LB_0LC---_0RA1RD_1RE0LE_0LF0RG_0RA1LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_0LA1LD_1LE0RE_0RF0LG_0LA1RF_1LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_16 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LC0LD_0LE1RC_0RF1RA_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RC0RD_0RE1LC_0LF1LA_1LA---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_17 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_0LB1RE_1RF---_1RG0RG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_0RB1LE_1LF---_1LG0LG_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_18 : ~halts (TM_from_str "1RB0LC_0LC0RB_0RF1LD_0LE---_1RF0LB_1RG0RD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LB_0LF1RD_0RE---_1LF0RB_1LG0LD_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_19 : ~halts (TM_from_str "1RB0LC_0LC1RD_0RF0LD_1RE0RB_1LA0RG_1LE---_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_0LF0RD_1LE0LB_1RA0LG_1RE---_1RF1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_20 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LC0LD_1LE1LF_1RF0LG_---0RA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RC0RD_1RE1RF_1LF0RG_---0LA_1LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_21 : ~halts (TM_from_str "1RB0LC_1LC---_1LD1LC_0RE1RA_1RG0RF_1RA1RE_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD1RC_0LE1LA_1LG0LF_1LA1LE_1RF0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_22 : ~halts (TM_from_str "1RB0LC_1LC1RB_---0LD_1LE0RF_1RF0LE_0LG0RD_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_---0RD_1RE0LF_1LF0RE_0RG0LD_1LB1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6688_23 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RD_1LA0LE_0RA0LF_0LG---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LD_1RA0RE_0LA0RF_0RG---_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6688_24 : ~halts (TM_from_str "1RB0LC_1RC1LC_1RD0LB_1LE1RF_0LG0LF_1LB0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1LD0RB_1RE1LF_0RG0RF_1RB0LD_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
