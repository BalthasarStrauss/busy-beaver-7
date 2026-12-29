(* CTL7D_6901.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6901) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_00 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0LD1RE_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0RD1LE_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_01 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF0LG_0RB0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF0RG_0LB0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_02 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF1LA_1LE0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF1RA_1RE0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_03 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1LE_0RE1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1RE_0LE1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_04 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1LE_0RF---_0RG1RF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1RE_0LF---_0LG1LF_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_05 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0LE1RF_0RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0RE1LF_0LG---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_06 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0LE1RF_0RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0RE1LF_0LG---_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_07 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_1LE1RF_---0RG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_1RE1LF_---0LG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_08 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE---_0RE1RF_0RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE---_0LE1LF_0LG---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_09 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE---_0RE1RF_0RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE---_0LE1LF_0LG---_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_10 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1LD_0RD1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1RD_0LD1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_11 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0RC_1RE0LA_1RA1RF_1RC0RA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD0LC_1LE0RA_1LA1LF_1LC0LA_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6901_12 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RC0LD_1LE0RF_1RF0LE_1LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_0LC0RD_1RE0LF_1LF0RE_1RB0LD_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_13 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RF0LD_1RE1LA_0RE1RC_0LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LF0RD_1LE1RA_0LE1LC_0RA0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_14 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC1RD_0RG1LB_1RF1LA_0RC---_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LC1LD_0LG1RB_1LF1RA_0LC---_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_15 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LF1LD_1RE1LG_1RC0RE_1LA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RF1RD_1LE1RG_1LC0LE_1RA0RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_16 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA0RD_0RA1RE_1LB0RC_0LE1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA0LD_0LA1LE_1RB0LC_0RE1LB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_17 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA0RD_0RA1RE_1LB0RC_0LE1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA0LD_0LA1LE_1RB0LC_0RE1LF_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_18 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LA0LD_1RE0LE_1RC0RF_1RD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RA0RD_1LE0RE_1LC0LF_1LD---_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6901_19 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RA0LD_1LE0RE_0LF0LA_1LA---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LA0RD_1RE0LE_0RF0RA_1RA---_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6901_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RA0LD_1LE1LA_1LF0LA_1RC---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LA0RD_1RE1RA_1RF0RA_1LC---_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6901_21 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LD_1RE0LE_1RC0RF_1RD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RD_1LE0RE_1LC0LF_1LD---_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6901_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LD_0LE1RF_1LA1RE_0RC---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RD_0RE1LF_1RA1LE_0LC---_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6901_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_1LB0RB_1LF0LF_1LA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE0LD_1RB0LB_1RF0RF_1RA0LC_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6901_24 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LD1RD_1LF1LE_---0RC_1RB1LA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RD1LD_1RF1RE_---0LC_1LB1RA_1RB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
