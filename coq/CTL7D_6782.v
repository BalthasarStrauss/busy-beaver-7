(* CTL7D_6782.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6782) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LA0LB_0RF1LG_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1RA0RB_0LF1RG_1LD0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LA_1RC0LB_1RC---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LA0RD_1RE1RA_1LC0RB_1LC---_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_02 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RG_0RA1LE_0LE1LF_0LC0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD0LG_0LA1RE_0RE1RF_0RC0RF_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_03 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RE_1LB0LB_1LF0RA_1LF1LC_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LE_1RB0RB_1RF0LA_1RF1RC_0LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_04 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_1RE0RE_1LF1RD_1RA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LC_1LE0LE_1RF1LD_1LA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RA_1RE0RE_1LB0LB_1LB1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LA_1LE0LE_1RB0RB_1RB1RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD---_1LE1RE_1LA0LF_1LE0LE_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD---_1RE1LE_1RA0RF_1RE0RE_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_07 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD---_1LE0LB_1RA0LF_1LB1LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD---_1RE0RB_1LA0RF_1RB1RG_0RE0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_08 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1LC1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1RC1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1LC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1RC1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD0LB_1LD1LE_1RF0LG_0RC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_0LD0RB_1RD1RE_1LF0RG_0LC1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_11 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1RD_1RE---_1RC0LA_0LG1RF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1RE1LD_1LE---_1LC0RA_0RG1LF_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_12 : ~halts (TM_from_str "1RB1LA_0LC1RC_---1RD_1RE0LG_0RF0RE_1LG1RF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LC_---1LD_1LE0RG_0LF0LE_1RG1LF_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF0LD_1RE1LG_0RB1RB_1LA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1LF0RD_1LE1RG_0LB1LB_1RA---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_14 : ~halts (TM_from_str "1RB1LA_0LC1RF_0RA1RD_0RE---_1LE0LA_0RG0LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_0LA1LD_0LE---_1RE0RA_0LG0RF_1LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_15 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD0RE_1LE0LA_---1LF_1RG1LB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RD0LE_1RE0RA_---1RF_1LG1RB_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_16 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LC1LD_1RE1LG_0LA1RF_0RB1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RC1RD_1LE1RG_0RA1LF_0LB1LF_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_17 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RE_1LE1LB_0RF1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LE_1RE1RB_0LF1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_18 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_0RD1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_0LD1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LG_0LD1LE_0LF0LE_1LA---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD0RG_0RD1RE_0RF0RE_1RA---_1LG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_20 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0LG_0RE1RD_0RF1LB_1LF1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0RG_0LE1LD_0LF1RB_1RF1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_21 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1RF0LA_1LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1LF0RA_1RB1LG_1LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_22 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD1RF_1RG0LA_1RA1RC_0LF0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD1LF_1LG0RA_1LA1LC_0RF0LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6782_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LA_1LC1RG_0LF1RE_1RA1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RA_1RC1LG_0RF1LE_1LA1RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6782_24 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_0LA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
