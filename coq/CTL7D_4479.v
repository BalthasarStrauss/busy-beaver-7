(* CTL7D_4479.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4479) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_00 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF0LD_1LE0LC_0RF---_1RC0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_1LF0RD_1RE0RC_0LF---_1LC0RG_1RF1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_01 : ~halts (TM_from_str "1RB0RB_0LC0RD_1LA0LB_1LE1RG_0LE0LF_1LC---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LD_1RA0RB_1RE1LG_0RE0RF_1RC---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD0LC_1RA0RF_0LD0LG_1RG---_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LD0RC_1LA0LF_0RD0RG_1LG---_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_03 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1LC1RA_---0RA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1RC1LA_---0LA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4479_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD1RC_1LE1RA_1LB1LF_1RG0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_0LD1LC_1RE1LA_1RB1RF_1LG0RB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_05 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF1LD_1RD1LE_1RF1LB_1RA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF1RD_1LD1RE_1LF1RB_1LA1RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LG0LD_1RA0LE_0RF0LF_1RD1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RG0RD_1LA0RE_0LF0RF_1LD1RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LG_0LE---_1LF0LF_1RE0RA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0RG_0RE---_1RF0RF_1LE0LA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4479_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0RG0RF_1LD1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LB_1RA0RC_0LG0LF_1RD1LB_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_0LC1LA_---0LF_1RG1LF_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RE_0RC1RA_---0RF_1LG1RF_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_10 : ~halts (TM_from_str "1RB1LE_1RC1LC_1RD1RG_1LA---_0LA0LF_0RB0LC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1LD1LG_1RA---_0RA0RF_0LB0RC_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4479_11 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0RC_0LC---_0LA1RD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0LC_0RC---_0RA1LD_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
