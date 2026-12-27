(* CTL7D_5216.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5216) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RG_1RE1RB_1LA0LF_0LE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LG_1LE1LB_1RA0RF_0RE0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LC_1LE1RG_0LA1LA_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RC_1RE1LG_0RA1RA_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LE0RG_1LA0LB_1RD1LA_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RE0LG_1RA0RB_1LD1RA_1RG1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_03 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LC1RD_1RF1LA_0RE1LD_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1RC1LD_1LF1RA_0LE1RD_---1LG_0LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LE1RA_0LG1LA_0RD0RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1RE1LA_0RG1RA_0LD0LG_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RB1RD_1LA0RA_1LF0LD_1LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LB1LD_1RA0LA_1RF0RD_1RD0RG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_---1LD_0RE0RA_1LG1RF_0RD0RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_---1RD_0LE0LA_1RG1LF_0LD0LG_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA---_0LF1LC_0RC1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA---_0RF1RC_0LC1RG_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LB1LD_0RA0RE_1LA1LD_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RB1RD_0LA0LE_1RA1RD_1LD1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA1LD_0RA0LD_1LF---_0LD0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LA1RD_0LA0RD_1RF---_0RD0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_0RA0LA_0LF---_1RG1LD_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA1RD_0LA0RA_0RF---_1LG1RD_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_11 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LE1LD_1LE0RF_1RD0LB_0LA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RE1RD_1RE0LF_1LD0RB_0RA0LE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RD1RC_1LF---_0RG0LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0LD1LC_1RF---_0LG0RF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1LG1LA_1RC0LC_1RB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1RG1RA_1LC0RC_1LB0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_1RE0LE_1LD0LF_0LB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LA_1LE0RE_1RD0RF_0RB1RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_15 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LD_1LE1RG_1LF0LF_1RC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0RD_1RE1LG_1RF0RF_1LC0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_16 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RG_1LD1RA_1RF0LA_1RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD0LG_1RD1LA_1LF0RA_1LB1RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_17 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD0RB_1LE1LA_1RC---_1LG0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RD0LB_1RE1RA_1LC---_1RG0RD_1LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_18 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RA_1LD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LA_1RD0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_19 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LE_1RE1RB_1LA1LF_1LB1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RE_1LE1LB_1RA1RF_1RB1RG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_20 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_0RE0LB_1LF1LA_0LG---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_0LE0RB_1RF1RA_0RG---_1RA1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5216_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RF_0RE0LB_1LF0RF_0LG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LF_0LE0RB_1RF0LF_0RG---_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_22 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LF_0RE0RA_1LC1RF_1LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1RF_0LE0LA_1RC1LF_1RG0RD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_23 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD1LE_1LE1RB_1LA0LB_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0RD1RE_1RE1LB_1RA0RB_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5216_24 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RG1LD_0RE0LA_1RA0LF_0LC---_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LG1RD_0LE0RA_1LA0RF_0RC---_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
