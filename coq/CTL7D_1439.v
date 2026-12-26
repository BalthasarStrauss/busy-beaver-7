(* CTL7D_1439.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1439) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_00 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RE0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LE0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1439_01 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RG0LD_1RA0RE_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LG0RD_1LA0LE_0LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LG_1LA1LB_1LC1RF_0RB0RE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RG_1RA1RB_1RC1LF_0LB0LE_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_03 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1LC_1LA0LB_1RD1RF_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1RC_1RA0RB_1LD1LF_1LG0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1439_04 : ~halts (TM_from_str "1RB0LA_0LC1RF_0RA1LD_0LE1LC_1LB1RB_1RG0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_0LA1RD_0RE1RC_1RB1LB_1LG0RG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_05 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LD_1RE1LD_0RF1LC_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RD_1LE1RD_0LF1RC_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_06 : ~halts (TM_from_str "1RB0LA_0RC0RD_0RD1LE_1LE0RA_0LF---_1LG0LE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0LD1RE_1RE0LA_0RF---_1RG0RE_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1439_07 : ~halts (TM_from_str "1RB0LA_0RC0RD_1RD0RG_0LE0LG_1RA1RF_1LD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1LD0LG_0RE0RG_1LA1LF_1RD---_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1439_08 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD1RC_1LE1RB_1LG1LF_0LE0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD1LC_1RE1LB_1RG1RF_0RE0LF_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RD_1LE0RG_1RF0LC_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LD_1RE0LG_1LF0RC_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1439_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0LF_0RE1RC_0LC0RB_0RG1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0RF_0LE1LC_0RC0LB_0LG1LF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_11 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA0LD_1RE1RF_0RB---_1LG1LF_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA0RD_1LE1LF_0LB---_1RG1RF_1LD1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_12 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LE1LD_0LC1LG_0RE0RA_0RD1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RE1RD_0RC1RG_0LE0LA_0LD1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_13 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_0RB0LA_0LF1RG_0RA0LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_0LB0RA_0RF1LG_0LA0RB_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_14 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RD0LC_1LE1RF_1LC0LE_0RB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LD0RC_1RE1LF_1RC0RE_0LB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_15 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RC_0LE0LF_0RB1LF_1RA1LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LC_0RE0RF_0LB1RF_1LA1RG_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_16 : ~halts (TM_from_str "1RB0LA_1RC0LC_1RD1RG_1LE0RF_0RB0LF_0LE1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1LD1LG_1RE0LF_0LB0RF_0RE1RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_17 : ~halts (TM_from_str "1RB0LA_1RC0LG_1RD---_1LE1RF_0RA0RD_1LG0RF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1LD---_1RE1LF_0LA0LD_1RG0LF_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1439_18 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---1LG_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_19 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RF_1RA1LE_---0LF_0RG1RD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LF_1LA1RE_---0RF_0LG1LD_0RA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_20 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RC_0RE0LE_0LF0RE_1LG---_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LC_0LE0RE_0RF0LE_1RG---_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_21 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RF_0LE0RF_1RA1LE_1RE1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LF_0RE0LF_1LA1RE_1LE1RC_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_22 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC1LE_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1RE1RA_0RC1RE_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_23 : ~halts (TM_from_str "1RB0LB_0LC1RD_---1LD_1RE0LA_1LC0RF_1RE1RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_---1RD_1LE0RA_1RC0LF_1LE1LG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1439_24 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LF_1LG1RF_1RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RF_1RG1LF_1LG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
