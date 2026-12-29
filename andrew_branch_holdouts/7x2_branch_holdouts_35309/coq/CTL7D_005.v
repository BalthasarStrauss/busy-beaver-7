(* CTL7D_005.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_1LA0LA_---0RF_1RB0RC_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_1RA0RA_---0LF_1LB0LC_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_1LA0LA_---0RF_1RB0RE_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_1RA0RA_---0LF_1LB0LE_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_1LA0LA_---0RF_1RB1RC_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_1RA0RA_---0LF_1LB1LC_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_1LA0LA_---0RF_1RB1RE_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_1RA0RA_---0LF_1LB1LE_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC1RE_0LD---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RF_0LC1LE_0RD---_0LF1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC1RE_0LD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RF_0LC1LE_0RD---_1RA1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_1RA1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_08 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_09 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_10 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LB_0RF0LE_---1RC_1RA1LF_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LD0RB_0LF0RE_---1LC_1LA1RF_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_12 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RF1LD_1LE0LE_1RB0LG_---0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LF1RD_1RE0RE_1LB0RG_---0LA_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LE1RG_1LC0LE_0RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RE1LG_1RC0RE_0LA0LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_14 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_15 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_16 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RA1LA_1LE1RA_0LF---_1RD1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0LA1RA_1RE1LA_0RF---_1LD1RG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_17 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF1LA_1LE1RA_0LF---_1RD1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF1RA_1RE1LA_0RF---_1LD1RG_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_18 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RD1LA_1LE1RA_0LF---_1RD1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1LD1RA_1RE1LA_0RF---_1LD1RG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_19 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RF1LA_1LE1RA_0LF---_1RD1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1LF1RA_1RE1LA_0RF---_1LD1RG_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_20 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1LC_1RE0LC_1RA0LF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1RC_1LE0RC_1LA0RF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_21 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1LC_1RE0LC_1RA1RF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1RC_1LE0RC_1LA1LF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_22 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_23 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
