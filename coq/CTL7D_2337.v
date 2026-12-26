(* CTL7D_2337.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2337) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_01 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LG_1RF0RE_1RD0LG_1LG0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0RD1RG_1LF0LE_1LD0RG_1RG0LA_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_1RG0LC_1LF0LD_1RA0LA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_1LG0RC_1RF0RD_1LA0RA_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_03 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0RA_0LG0LA_0LF---_1LD1LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0LA_0RG0RA_0RF---_1RD1RB_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2337_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD0LD_1LE0RG_1RF0LE_0RC0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD0RD_1RE0LG_1LF0RE_0LC0LC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0LE_0LE---_1LF1LG_1RB1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0RE_0RE---_1RF1RG_1LB1LA_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD1RF_1LE0LA_0LA0LD_0RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD1LF_1RE0RA_0RA0RD_0LG---_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LG_0LE1RB_1LC0LF_---1LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RG_0RE1LB_1RC0RF_---1RC_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_08 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_---0LA_0LF1LC_1RB0RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_---0RA_0RF1RC_1LB0LG_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LD_---1RA_1LF0LA_1RG1RC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RD_---1LA_1RF0RA_1LG1LC_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RG_0LA1LD_---0LF_1LB0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LG_0RA1RD_---0RF_1RB0RF_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_11 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LE0RE_1LA0LA_0LE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1RE0LE_1RA0RA_0RE0LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RB_1LE1RB_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1LB_1RE1LB_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_13 : ~halts (TM_from_str "1RB1LF_0LC0LA_1RE1RD_0RC0RB_1LA---_0LA0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1LE1LD_0LC0LB_1RA---_0RA0RG_0LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1RE---_0RF1LF_0LG0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_1LE---_0LF1RF_0RG0LB_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_15 : ~halts (TM_from_str "1RB1LF_0LC1LE_0RG0RD_1LA0RA_1RC1LF_0LE1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RE_0LG0LD_1RA0LA_1LC1RF_0RE1RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_16 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LE0RD_0RC1RD_1LA1LE_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RE0LD_0LC1LD_1RA1RE_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_17 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RF0RD_0LE1RC_0RC---_1LA0LA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1LF0LD_0RE1LC_0LC---_1RA0RA_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_18 : ~halts (TM_from_str "1RB1LF_0RC---_1LC0RD_0RE0LA_1LE1RA_1LD0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RC0LD_0LE0RA_1RE1LA_1RD0RG_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_19 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1LC_1LE1RD_1LF0LC_1RA0RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1RC_1RE1LD_1RF0RC_1LA0LG_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2337_20 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1RA_1RE---_1LA1LG_1RG0RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1LA_1LE---_1RA1RG_1LG0LE_0RA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RA_0LE---_1LG0RF_0LC0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0LA_0RE---_1RG0LF_0RC0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_22 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD0RB_1LD1LA_0RA0LA_0RF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD0LB_1RD1RA_0LA0RA_0LF0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_23 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RB_1LE1LA_0LG0LF_0LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LB_1RE1RA_0RG0RF_0RA0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2337_24 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RF0RD_0RE1RB_0LC---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LF0LD_0LE1LB_0RC---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
