(* CTL7D_1302.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1302) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_00 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RG_0LE1LA_1LF0LA_---1LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD1LG_0RE1RA_1RF0RA_---1RC_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1302_01 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0LG_0RE0RC_0RF0RA_1LG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1LD0RG_0LE0LC_0LF0LA_1RG---_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_02 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RB_1LE0RF_1LF0LE_0LA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1LD0LB_1RE0LF_1RF0RE_0RA1RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_03 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RC_1RE0RB_0RF0LA_0LG---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LC_1LE0LB_0LF0RA_0RG---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_04 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RC_1RE0RB_0RF0LA_1LA---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LC_1LE0LB_0LF0RA_1RA---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_05 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RC_1RE0RB_0RF0LA_1LD---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LC_1LE0LB_0LF0RA_1RD---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_06 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RC_1RE0RB_1RF0LA_0LA---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LC_1LE0LB_1LF0RA_0RA---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_07 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RC_1RE0RB_1RF0LA_1LD---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LC_1LE0LB_1LF0RA_1RD---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_08 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RD_0RF1LE_0RB0LB_0LF0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB0LD_0LF1RE_0LB0RB_0RF0RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_09 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RD_0RF1LE_0RF0LB_1LF0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB0LD_0LF1RE_0LF0RB_1RF0RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1302_10 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RF_0LF1LE_0LC0LB_0RB0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB0LF_0RF1RE_0RC0RB_0LB0RA_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1302_11 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB1RF_1LB0RE_1RD0RB_0RG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB1LF_1RB0LE_1LD0LB_0LG0RA_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_12 : ~halts (TM_from_str "1RB1LG_1RC1LD_1RD0RA_0LE0RG_---1LF_0LB0LA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1LD0LA_0RE0LG_---1RF_0RB0RA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1302_13 : ~halts (TM_from_str "1RB1LG_1RC1LE_0LD1RD_1LB0RE_1LF0RC_1LG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_0RD1LD_1RB0LE_1RF0LC_1RG---_0RA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1302_14 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RC_0LA1LE_0LF1LF_1LC0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD0LC_0RA1RE_0RF1RF_1RC0RF_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_15 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RF_---1LB_0LB0LD_1LA0RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LF_---1RB_0RB0RD_1RA0LG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_16 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RF_0RE---_1LF0LE_0LA0RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1LD0LF_0LE---_1RF0RE_0RA0LB_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1302_17 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LG_1RE1RB_1RF---_1LA0LB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RG_1LE1LB_1LF---_1RA0RB_1RB1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_18 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0RD_1LE0RF_0LF---_1LD0LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0LD_1RE0LF_0RF---_1RD0RG_0RA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_19 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1RF0LC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1LE_1LF0RC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_20 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1RF0RC_1LE1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1LE_1LF0LC_1RE1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_21 : ~halts (TM_from_str "1RB1LG_1RC1LG_0LD0RF_1RG1LE_---0LF_1RD0RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RG_0RD0LF_1LG1RE_---0RF_1LD0LA_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_22 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD1RF_1RB1LE_1LF1LC_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD1LF_1LB1RE_1RF1RC_1LG0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_23 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_0LF0LE_0RD1RC_1LA---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_0RF0RE_0LD1LC_1RA---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1302_24 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_0LF0LE_1LA0RF_0LB---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_0RF0RE_1RA0LF_0RB---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
