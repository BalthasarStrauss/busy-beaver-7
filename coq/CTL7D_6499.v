(* CTL7D_6499.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6499) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_00 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_0RA---_1LF1RB_0LA0LF_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_0LA---_1RF1LB_0RA0RF_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_01 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RF_1RC0LE_1RB0LD_1LG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LF_1LC0RE_1LB0RD_1RG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6499_02 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RG0LD_1LE1LC_0RA0LB_1RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LG0RD_1RE1RC_0LA0RB_1LG---_1LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6499_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LB_0LC1LE_0RA1RG_1RD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RB_0RC1RE_0LA1LG_1LD0RG_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RB_1LB1LE_0RA0RB_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LB_1RB1RE_0LA0LB_1LG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_05 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LA_1LE0LE_1RB0LD_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0RA_1RE0RE_1LB0RD_0LA1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_06 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD0LE_0RA1LC_0LD0RC_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD0RE_0LA1RC_0RD0LC_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_07 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LC1LD_1LA0LD_1LC0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0RC1RD_1RA0RD_1RC0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6499_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RA_1LE1LD_1RC0LF_0LD0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LA_1RE1RD_1LC0RF_0RD0LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
