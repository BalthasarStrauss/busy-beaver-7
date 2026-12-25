(* CTL7D_153.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 153) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_00 : ~halts (TM_from_str "1RB1RB_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_01 : ~halts (TM_from_str "1RB1RB_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC1LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_02 : ~halts (TM_from_str "1RB1RC_0LA0LG_1LD1RA_1LF0LE_1LC1LB_0RC---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RG_1RD1LA_1RF0RE_1RC1RB_0LC---_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_03 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD---_0RE0RA_1RF0LF_1LE0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD---_0LE0LA_1LF0RF_1RE0RG_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_04 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD---_0RE0RA_1RF0LF_1LE0LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD---_0LE0LA_1LF0RF_1RE0RG_1RD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_05 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD1LD_1LA0LE_0LB1LD_0LF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1LD1RD_1RA0RE_0RB1RD_0RF1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_06 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1LD_1LC1LA_0RA0LG_---1RE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1RE1RD_1RC1RA_0LA0RG_---1LE_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_07 : ~halts (TM_from_str "1RB1RC_0LC1LG_1RE1RD_1LE0LB_0RF0RA_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RG_1LE1LD_1RE0RB_0LF0LA_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_08 : ~halts (TM_from_str "1RB1RC_0LC1RC_1RE0LD_0LE0LC_0RF0RG_1LB1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LC_1LE0RD_0RE0RC_0LF0LG_1RB1RG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_09 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_1RE0LC_1LD0RG_0RA0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LD_1LF0RD_1LE0RC_1RD0LG_0LA0LF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_10 : ~halts (TM_from_str "1RB1RC_0LC1RE_1LF1LD_1LA1LC_0RG0RA_0RB0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_1RF1RD_1RA1RC_0LG0LA_0LB0RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_11 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RF_0LF0RB_1LG0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LE_1RE0LF_0RF0LB_1RG0RG_1LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_12 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RF_1RE1RG_1LB1LE_---0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD1LF_1LE1LG_1RB1RE_---0LG_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RA_1LE1RG_1LF1LE_0LA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD0LA_1RE1LG_1RF1RE_0RA1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_14 : ~halts (TM_from_str "1RB1RC_0RC0LF_1RD1RF_1RE0RB_1LB---_1LG1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1LD1LF_1LE0LB_1RB---_1RG1LG_0RB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_15 : ~halts (TM_from_str "1RB1RC_0RC0LG_1RD1RG_0RE0RB_1LF---_0LB0LA_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1LD1LG_0LE0LB_1RF---_0RB0RA_1RF1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_16 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RC_0LE0LD_1RA0RC_1LG1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RG1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_17 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD1RC_1LE0LG_0LF0LE_0RA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD1LC_1RE0RG_0RF0RE_0LA0RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_18 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD1RC_1LE0RF_0LF0LE_0RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD1LC_1RE0LF_0RF0RE_0LA0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_19 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD1RC_1LE1LG_0LF0LE_0RA0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD1LC_1RE1RG_0RF0RE_0LA0RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_20 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD1RG_1LE0RF_0LF0LE_0RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD1LG_1RE0LF_0RF0RE_0LA0RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_21 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0LG_0LE0LD_1RA0LF_1LD0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0RG_0RE0RD_1LA0RF_1RD0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_22 : ~halts (TM_from_str "1RB1RC_1LA---_0LG0RD_1RE1LG_1RF0LD_1LD0RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RG0LD_1LE1RG_1LF0RD_1RD0LC_1LA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_23 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_1RE0RG_1LF0RC_1LD1LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RE1LD_1LE0LG_1RF0LC_1RD1RG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_153_24 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RE0LD_0LC1LC_1RG0RF_1LB---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RC_0LE0RD_0RC1RC_1LG0LF_1RB---_1LA1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
