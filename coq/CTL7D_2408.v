(* CTL7D_2408.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2408) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_0RB1LE_---0LF_1RD0LD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_0LB1RE_---0RF_1LD0RD_0RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_01 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1LC_0RE1RG_1LF0LA_1LA1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1RC_0LE1LG_1RF0RA_1RA1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_02 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RF_0LC1LE_1RG0RA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LF0RD_1RE1LF_0RC1RE_1LG0LA_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_03 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LE1LD_1RA---_0LF1LE_1LD0LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1RE1RD_1LA---_0RF1RE_1RD0RG_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2408_04 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RA0LD_1LC0LE_1LF1LB_---0RE_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LA0RD_1RC0RE_1RF1RB_---0LE_1RE1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_05 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RA0LD_1LC0RE_1LB1RF_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LD_1LA0RD_1RC0LE_1RB1LF_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_06 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RF1LD_1LA0RF_---1RC_0RA0LG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LF1RD_1RA0LF_---1LC_0LA0RG_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2408_07 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF1RD_1LD1LE_1LB0LD_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF1LD_1RD1RE_1RB0RD_1LB1RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2408_08 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RF_1LE1LC_1RA0LC_0RD1RG_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0LF_1RE1RC_1LA0RC_0LD1LG_0LE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2408_09 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RD_1LE1RF_1LB1LE_---0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD1LD_1RE1LF_1RB1RE_---0LG_0LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_10 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE0RC_1LB0LD_0RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE0LC_1RB0RD_0LG0LA_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_11 : ~halts (TM_from_str "1RB0RC_0RC1RC_1LD1RA_1LE0LF_0LA0LD_1LG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1RD1LA_1RE0RF_0RA0RD_1RG0LB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_12 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD1RA_1RE---_0LF0RG_1LB1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_1LD1LA_1LE---_0RF0LG_1RB1RG_0RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2408_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LE1LD_0LC1LB_1LA1LG_1RC0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1RE1RD_0RC1RB_1RA1RG_1LC0LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_14 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LD_1RA1RE_0RG1LF_0LA1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RD_1LA1LE_0LG1RF_0RA1RE_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_15 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_1LG1LB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_1RG1RB_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_16 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_1LG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_1RG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_17 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RG_---0LF_1LG1LG_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LG_---0RF_1RG1RG_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_18 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_0RC1RG_1LB1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_0LC1LG_1RB1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_19 : ~halts (TM_from_str "1RB0RC_1LC0RA_---1LD_1RE0LG_0LD0RF_1RG0LD_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_---1RD_1LE0RG_0RD0LF_1LG0RD_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_20 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC1LD_1LF1RF_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_0RC1RD_1RF1LF_1LG1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_21 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD0RG_1RD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD0LG_1LD0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_22 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_1LC1LE_1LF1RE_---1LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_1RC1RE_1RF1LE_---1RG_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_23 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_0RE0LC_1RF0LB_0RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_0LE0RC_1LF0RB_0LB1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2408_24 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0RG_1LE0LD_1RF0LC_---0RB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD0LG_1RE0RD_1LF0RC_---0LB_0RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
