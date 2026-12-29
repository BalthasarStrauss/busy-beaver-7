(* CTL7D_6565.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6565) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6565_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RC_1LE1RB_0LB0LF_1LB1LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LC_1RE1LB_0RB0RF_1RB1RE_1RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LF_1LE0LD_0RF0LD_1LG1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RF_1RE0RD_0LF0RD_1RG1LA_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6565_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_1LB0RF_1RC0RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_1RB0LF_1LC0LA_0RC1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_04 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_1LE0LF_0LB1LE_1LB1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LA_1RE0RF_0RB1RE_1RB1RG_0RD0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_0RG0RC_1LF0LD_1RE0LE_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_0LG0LC_1RF0RD_1LE0RE_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_06 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1LE1RE_0LF0RD_0RG0LE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1RE1LE_0RF0LD_0LG0RE_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF0LE_0RC1LC_1RG0RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF0RE_0LC1RC_1LG0LA_0RD1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6565_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RA1LD_0RE1LC_1RG1RC_0RE0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LA1RD_0LE1RC_1LG1LC_0LE0LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6565_09 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LF0LD_0LE0RE_1LF1LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RF0RD_0RE0LE_1RF1RB_0LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6565_10 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RA1RD_1RE0LE_0LA0RG_1LA---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LA1LD_1LE0RE_0RA0LG_1RA---_1LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_11 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RB_0LE1RG_1RD0LF_1LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1LB_0RE1LG_1LD0RF_1RE0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_12 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE0LC_1RF---_1RG0RA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE0RC_1LF---_1LG0LA_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_13 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LF0LD_1LE0RG_0RA1RA_0LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0RF0RD_1RE0LG_0LA1LA_0RG1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC0LA_0RF0RA_1LG---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC0RA_0LF0LA_1RG---_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_15 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RA_1RE1LF_1RC0RE_0RF0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LA_1LE1RF_1LC0LE_0LF0RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_16 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RA_1RE0LG_1LF0RE_0RG---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LA_1LE0RG_1RF0LE_0LG---_1RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_17 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LC_1RE0RD_1RF---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RC_1LE0LD_1LF---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_18 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LF_0RE0LB_1RF1RD_1LG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RF_0LE0RB_1LF1LD_1RG1RB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_19 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA0LD_1LF0RB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LE0RD_1RA0RD_1RF0LB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_0LE0RC_1RG1RF_0LA---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_0RE0LC_1LG1LF_0RA---_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6565_22 : ~halts (TM_from_str "1RB0LD_1LC---_1LE1RA_1RF0RE_1LF1RD_1LG0RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RE1LA_1LF0LE_1RF1LD_1RG0LC_1LE0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_23 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LB_0RA1LB_0RF0RG_1RC0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RB_0LA1RB_0LF0LG_1LC0LC_---1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6565_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RD_0RG0LC_1RF---_0LA1RB_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LD_0LG0RC_1LF---_0RA1LB_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
