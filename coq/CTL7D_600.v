(* CTL7D_600.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 600) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_00 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA0LC_1LB1RC_---1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA0RC_1RB1LC_---1LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_01 : ~halts (TM_from_str "1RB0LA_0RC1LE_1RD0LG_0RE0RG_1LD1LF_1LB---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1LD0RG_0LE0LG_1RD1RF_1RB---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD1RE_1LA---_1LF0RC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1LD1LE_1RA---_1RF0LC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RG_0RF---_1RA0RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LG_0LF---_1LA0LG_0LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1LA_0LC0LG_1RF0RC_---1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1RA_0RC0RG_1LF0LC_---1LG_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LB_1RB1LF_0RD0RA_0LG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RB_1LB1RF_0LD0LA_0RG---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LE1LD_0LC1LF_0RD1RG_1LA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RE1RD_0RC1RF_0LD1LG_1RA---_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_600_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC0LG_1RA0RF_1RC---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC0RG_1LA0LF_1LC---_0RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_600_08 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1RG0LE_0RF1LB_0RG1RF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1LG0RE_0LF1RB_0LG1LF_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LA_0LG1LE_1RF1RF_1RA0RE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RA_0RG1RE_1LF1LF_1LA0LE_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_10 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LG_1RE1LD_0LF0RA_0LD1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RG_1LE1RD_0RF0LA_0RD1RG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_11 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RC_0LE0LF_0RB1LF_1RA1LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LC_0RE0RF_0LB1RF_1LA1RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_12 : ~halts (TM_from_str "1RB0LA_1RC0LB_1RD0RC_1LE0RG_---0LF_1LD1LA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_1LD0LC_1RE0LG_---0RF_1RD1RA_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_600_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RG0LE_0RF1LE_1LD0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LG0RE_0LF1RE_1RD0RB_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_14 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RF1LA_---1RA_0RG1RA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LF1RA_---1LA_0LG1LA_1LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_600_15 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RG_---0LE_1RF1LE_0RA1LD_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LG_---0RE_1LF1RE_0LA1RD_0LD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_16 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0RA_1LE0LA_1LB1LE_---1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1LD0LA_1RE0RA_1RB1RE_---1RG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_17 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RF_0LE0RD_1LA---_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD0LF_0RE0LD_1RA---_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_18 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LC1RD_1RE0LE_1LF0RB_0LA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0RC1LD_1LE0RE_1RF0LB_0RA1RE_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_600_19 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RD_1RF0LE_1LA0RC_1RE0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LD_1LF0RE_1RA0LC_1LE0LD_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_20 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RF_1LE1LD_0LF0LE_1RE1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LF_1RE1RD_0RF0RE_1LE1RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_21 : ~halts (TM_from_str "1RB0LB_0LC1LA_0RD1LB_1RE---_0RF0LB_1RG0LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_0LD1RB_1LE---_0LF0RB_1LG0RC_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_22 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_1LA0RF_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_1RA0LF_---1LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_23 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RF0LD_0RE1LA_1LB1RG_0RE---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_1LF0RD_0LE1RA_1RB1LG_0LE---_0LB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_600_24 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RB1LD_1LC0LC_0RG1RF_0RB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1LB1RD_1RC0RC_0LG1LF_0LB1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
