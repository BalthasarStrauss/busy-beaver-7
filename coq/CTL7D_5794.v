(* CTL7D_5794.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5794) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_00 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LA_1LE0LE_0RF0LD_0RG1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD0RA_1RE0RE_0LF0RD_0LG1RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_01 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1LA0LE_0RB0LD_1RC---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_1RA0RE_0LB0RD_1LC---_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1LA0LE_0RF0LD_1RC---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_1RA0RE_0LF0RD_1LC---_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LE_0RD1LE_1RA0LF_0RA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0RE_0LD1RE_1LA0RF_0LA0RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5794_04 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RD1LD_1RA0LE_---0LF_0LD0LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LG_1LD1RD_1LA0RE_---0RF_0RD0RG_0LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_05 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD1LG_0LE0LF_0LF0LC_1LA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LA_1RD1RG_0RE0RF_0RF0RC_1RA0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_06 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD---_1LE0RB_1LD1LF_0LF1RA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD---_1RE0LB_1RD1RF_0RF1LA_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_07 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0LA1LF_0LG1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RB1LC_0RA1RF_0RG1RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_08 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0RE1RC_1LA---_1LA1LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_0LE1LC_1RA---_1RA1RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_09 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LB1LD_0RE0LE_1LF1RE_---1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RB1RD_0LE0RE_1RF1LE_---1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5794_10 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RE1LD_1RA0LF_1RD1RD_---0LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LE1RD_1LA0RF_1LD1LD_---0RG_0RD1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_---1LD_1LA0LF_1LC1RE_1LD1LG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_---1RD_1RA0RF_1RC1LE_1RD1RG_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RE0RD_0LD1RC_0RF0RG_1LD---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LE0LD_0RD1LC_0LF0LG_1RD---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5794_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LB0LD_0RE1LG_1LF1LA_1RA---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RB0RD_0LE1RG_1RF1RA_1LA---_1RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1LF1LG_1RF0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RF1RD_1RE0RC_1RF1RG_1LF0LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_15 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LE_0RB1LC_1LF0RA_1RE1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RE_0LB1RC_1RF0LA_1LE1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_16 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RG_---1LE_0RB1LF_1RA1LD_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LG_---1RE_0LB1RF_1LA1RD_1RG0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_17 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0RC_1LE1LG_0LE0RF_0LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0LC_1RE1RG_0RE0LF_0RA0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_18 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD1LA_---1LE_0LA0LB_0RG0LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD1RA_---1RE_0RA0RB_0LG0RG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_19 : ~halts (TM_from_str "1RB0RB_1RC1RB_1RD0LE_1LE---_0RB1LF_1RA0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1LD0RE_1RE---_0LB1RF_1LA0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5794_20 : ~halts (TM_from_str "1RB0RC_0LA1RG_1LD0RD_1LE0LB_1RF0LC_1RA0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LG_1RD0LD_1RE0RB_1LF0RC_1LA0LF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_21 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD0RG_1LB1LE_1RF0RA_---1RD_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_0LD0LG_1RB1RE_1LF0LA_---1LD_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_22 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LD1RC_0RA1LE_0LB1LF_0LE0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RD1LC_0LA1RE_0RB1RF_0RE0RD_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_23 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LD1RC_0RA1LE_0LB1LF_0LE0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RD1LC_0LA1RE_0RB1RF_0RE0RD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5794_24 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LG_1LE0RD_1LF1LC_0LE0LA_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RG_1RE0LD_1RF1RC_0RE0RA_0LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
