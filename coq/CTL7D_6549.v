(* CTL7D_6549.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6549) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_00 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD1LF_1LE0LB_0RF0LD_1LC1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD1RF_1RE0RB_0LF0RD_1RC1LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_01 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1RD_0LE0RD_0RB0LE_1LG0LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF1LD_0RE0LD_0LB0RE_1RG0RD_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_02 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD0LB_0RF1RE_0RD1LA_1RA---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD0RB_0LF1LE_0LD1RA_1LA---_1LB1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_03 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0LB_0LF0RE_---1LC_1RF1RA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0RB_0RF0LE_---1RC_1LF1LA_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA1LD_0LB0LB_0RF0RC_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LA1RD_0RB0RB_0LF0LC_---0LG_1LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_05 : ~halts (TM_from_str "1RB1LA_1RC0LG_0RD0RG_1RE1RD_1RF0RC_1LA---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_0LD0LG_1LE1LD_1LF0LC_1RA---_0RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_06 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0LD_0LE0LA_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0RD_0RE0RA_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_07 : ~halts (TM_from_str "1RB1LB_1LC0RG_---0LD_1LE0RF_1RF0LE_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_---0RD_1RE0LF_1LF0RE_1RG0LD_1LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_08 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD1RE_1RC0LB_1RG1RF_0RD---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD1LE_1LC0RB_1LG1LF_0LD---_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LF_0RE0LB_0LA1LE_0RA---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RF_0LE0RB_0RA1RE_0LA---_0LB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_10 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LC_0LE1RA_0RF0RE_1RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RC_0RE1LA_0LF0LE_1LG1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_11 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RA1LD_0LE0LC_0RA0RC_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LA1RD_0RE0RC_0LA0LC_1LG1LC_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_12 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_0LG1LE_0LF1RF_1LA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_0RG1RE_0RF1LF_1RA0RB_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_13 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA1LC_1RE0LC_1RF1LE_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA1RC_1LE0RC_1LF1RE_0RD0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_14 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LD_1LE1RE_0LG0LF_0LD0RA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RD_1RE1LE_0RG0RF_0RD0LA_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_15 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RB_1LE1RE_0LA0RD_0RG1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LB_1RE1LE_0RA0LD_0LG1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_0RE0LB_---1LC_1RB0RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LF_0LE0RB_---1RC_1LB0LC_1RD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_17 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD0RF_1LA1RA_0LA0LE_1RG1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD0LF_1RA1LA_0RA0RE_1LG1RG_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_18 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RF_1LA1RC_0LF0RF_0RC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LF_1RA1LC_0RF0LF_0LC0RD_0LA---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_19 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA1RG_1RG0LC_1LC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA1LG_1LG0RC_1RC0LE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_20 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1LG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_21 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LE_1LE1LF_0RB---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RE_1RE1RF_0LB---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6549_22 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD0RA_1LB0LF_1RA1LF_1RB0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD0LA_1RB0RF_1LA1RF_1LB0RD_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_23 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RC0LD_1LE0RF_1RF0LE_1LB0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LC0RD_1RE0LF_1LF0RE_1RB0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6549_24 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD1RE_0LA0LC_0RF---_1RD0RB_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD1LE_0RA0RC_0LF---_1LD0LB_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
