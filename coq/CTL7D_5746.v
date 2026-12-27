(* CTL7D_5746.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5746) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_00 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD0RC_0RB1LE_0LA1LF_1LC1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD0LC_0LB1RE_0RA1RF_1RC1RB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_01 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_0LA1RD_1LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_1LE0RC_0RA1LD_1RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5746_02 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RG_0RG0LE_1RA0LF_---0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LG_0LG0RE_1LA0RF_---0RG_0RE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_03 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LG_0RB1LE_0LF0LA_0RG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RG_0LB1RE_0RF0RA_0LG---_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_04 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5746_05 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RG_0RG0LE_0RC0LF_---0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LG_0LG0RE_0LC0RF_---0RG_0RE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_06 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD1RG_0RC0LE_1RD1LF_0RB0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD1LG_0LC0RE_1LD1RF_0LB0RA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_0LF0LE_1RB0RA_0RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_0RF0RE_1LB0LA_0LG1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_0LF0LE_1RB0RA_1RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_0RF0RE_1LB0LA_1LG1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_09 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RC_1LB1RE_1LF0LB_1LB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1LC_1RB1LE_1RF0RB_1RB0RG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_0RB0LE_0RE0LF_1RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RC_0LB0RE_0LE0RF_1LA0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1LD_1RB0LE_0LC0RG_0RE0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1RD_1LB0RE_0RC0LG_0LE0RA_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_12 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RG1RD_---0RE_1RF0LB_1LA1RE_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LG1LD_---0LE_1LF0RB_1RA1LE_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_13 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LE_1LC1RF_1LD0LA_0RE0RG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RE_1RC1LF_1RD0RA_0LE0LG_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_14 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD0RA_0LE---_0LF0LF_0RG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_0LD0LA_0RE---_0RF0RF_0LG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_0RE0LA_0LF0RG_1LC---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LA_0LE0RA_0RF0LG_1RC---_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5746_16 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RD_1LD0LA_1LF0LA_1LA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0LD_1RD0RA_1RF0RA_1RA0RG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_18 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RB_0RC0LE_0LF0LD_1RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LB_0LC0RE_0RF0RD_1LB0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_19 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RC_1LA0LA_0RF0LD_0RC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LC_1RA0RA_0LF0RD_0LC1LF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_20 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_1RC1LG_1LG0LF_0RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_1LC1RG_1RG0RF_0LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_21 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RE1RD_1RE1RA_1LA0RD_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0LE1LD_1LE1LA_1RA0LD_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_22 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD---_0LB1RG_1LA0LA_0RF0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD---_0RB1LG_1RA0RA_0LF0LG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_23 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0RB0LG_0LE1RA_0RD0RF_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0LB0RG_0RE1LA_0LD0LF_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5746_24 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD1RA_1RE1LD_1LA1RC_1LG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RD1LA_1LE1RD_1RA1LC_1RG0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
