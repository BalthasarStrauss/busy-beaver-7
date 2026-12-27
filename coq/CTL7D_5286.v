(* CTL7D_5286.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_0RD1RF_0RC---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_0LD1LF_0LC---_1RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_0RG1RF_0RC---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_0LG1LF_0LC---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB1LF_0RD1RF_0RC---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB1RF_0LD1LF_0LC---_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_03 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1LD_0LB1RB_---0RF_0RG0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1RD_0RB1LB_---0LF_0LG0RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_04 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1RA0LF_0RE1RC_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1LA0RF_0LE1LC_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5286_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RB0LD_1LE0RA_0LC0LA_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LB0RD_1RE0LA_0RC0RA_1LC0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_06 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RF_1LE1LA_1RC1LD_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1LD0LF_1RE1RA_1LC1RD_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LC_1RE1LC_---0RF_0RG0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RC_1LE1RC_---0LF_0LG0RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LD0LC_1LE0RE_0RA0LC_0RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RD0RC_1RE0LE_0LA0RC_0LC1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5286_09 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE1LD_1RD1LB_0RA1RE_---1RG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE1RD_1LD1RB_0LA1LE_---1LG_0LE1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_---1LD_0LE1RG_1LF1LB_1RA0LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_---1RD_0RE1LG_1RF1RB_1LA0RE_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1LE1LG_1LC0RD_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1RE1RG_1RC0LD_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LD_0LE1LB_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RD_0RE1RB_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB---_1LG1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB---_1RG1LG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0RE1LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0LE1RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_15 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD1LB_0RE1LE_0RA0LC_---0RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD1RB_0LE1RE_0LA0RC_---0LG_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_16 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE1LD_1LB0LC_1RA1RA_0RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LE1RD_1RB0RC_1LA1LA_0LG0RG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_17 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RG_1LE1LD_1RA0LF_1LC0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LG_1RE1RD_1LA0RF_1RC0LA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_18 : ~halts (TM_from_str "1RB1RG_0LC1LC_1LE0RD_1LC1LG_0RF0LD_1RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_1RE0LD_1RC1RG_0LF0RD_1LC1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_19 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LD1LB_1RB0LC_0LD0RF_---1RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RD1RB_1LB0RC_0RD0LF_---1LA_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_20 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RD1RB_1LE0LA_1LF0LE_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LD1LB_1RE0RA_1RF0RE_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5286_21 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LF0LE_1RG1LD_1RB0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LA_0RF0RE_1LG1RD_1LB0RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5286_22 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_0LF0LC_1LC1RF_1RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LE_0RF0RC_1RC1LF_1LB0LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
