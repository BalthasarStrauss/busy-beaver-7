(* CTL7D_1793.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1793) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1LF_1RE0RA_1LC1RD_0RG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1RF_1LE0LA_1RC1LD_0LG0RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_01 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LC1LD_1LE0LC_1LA0LF_1RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_0RC1RD_1RE0RC_1RA0RF_1LG0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_02 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LD0LC_1LE1LD_1RA0LC_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_0RD0RC_1RE1RD_1LA0RC_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_03 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LB1LD_1LE0LC_0RF1LC_0RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1RB1RD_1RE0RC_0LF1RC_0LG1LA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_04 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RA_1LB1LC_1LD0LE_0RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD0LA_1RB1RC_1RD0RE_0LG0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_05 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1LF_1LE---_1RA0LA_1LC0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD1RF_1RE---_1LA0RA_1RC0RG_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_06 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1RD_0LE1LD_1LA0LC_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD1LD_0RE1RD_1RA0RC_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_07 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD0LB_1LE0LC_1RC0LD_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD0RB_1RE0RC_1LC0RD_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_08 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD1RA_1LE1LG_0RC0LE_0LD1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD1LA_1RE1RG_0LC0RE_0RD1LC_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_09 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD1RG_1LE0LD_0LF1LC_0RA0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD1LG_1RE0RD_0RF1RC_0LA0LD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_10 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LC1RD_1RA0LE_1RB0LD_1RB---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RC1LD_1LA0RE_1LB0RD_1LB---_0LE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_11 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RA_1LE1LC_0LG0RA_---1LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LA_1RE1RC_0RG0LA_---1RG_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_12 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RA_1LE1LC_0LG1RD_---1LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LA_1RE1RC_0RG1LD_---1RG_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_13 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RB_0RF0LE_1LC0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LB_0LF0RE_1RC0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_14 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RE_0RF0LE_1LC0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LE_0LF0RE_1RC0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_15 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RC_1LE0RA_1RB0LE_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LC_1RE0LA_1LB0RE_1LA0RG_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_16 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD1LE_1LC0RA_1RF1LC_---0LE_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD1RE_1RC0LA_1LF1RC_---0RE_1LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_17 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD1RB_1RE---_0LF1LF_1LA1LE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD1LB_1LE---_0RF1RF_1RA1RE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_18 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD0LG_1LE---_0RA1LC_0RC0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_0RD0RG_1RE---_0LA1RC_0LC0LF_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_19 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LD1RC_1RD0LE_0LD1LA_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1RD1LC_1LD0RE_0RD1RA_0LA0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_20 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE0LD_1LC1LG_1RA0RE_---0LE_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE0RD_1RC1RG_1LA0LE_---0RE_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1793_21 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE0LD_1LC1LG_1RF---_1RB0RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE0RD_1RC1RG_1LF---_1LB0LA_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_22 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE1LD_1LC1RG_1RA0LD_1LF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE1RD_1RC1LG_1LA0RD_1RF0LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_23 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1RC_1RE1LD_0RF0RA_0RG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1LC_1LE1RD_0LF0LA_0LG0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1793_24 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1RC_1RE1LD_1RA0RA_0RG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1LC_1LE1RD_1LA0LA_0LG0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
